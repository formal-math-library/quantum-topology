import Canon.Topology.Homotopy.HomotopyGroup.Relative

universe u

noncomputable section

open Metric ContinuousMap

namespace HomotopyGroup.Sanity

/-- Test (Davis–Kirk, Definition 6.43; Hatcher, p. 340): `π₀(X, x)` is the set of path
components of `X`, the class of a based map `f : I⁰ → X` going to the component of its value.
Catalogue: ht-def-homotopy-groups-2. -/
theorem zero_equiv (X : Type u) [TopologicalSpace X] (x : X) :
    ∃ e : HomotopyGroup (Fin 0) X x ≃ ZerothHomotopy X,
      ∀ f : GenLoop (Fin 0) X x, e ⟦f⟧ = ZerothHomotopy.mk (f 0) :=
  ⟨HomotopyGroup.pi0EquivZerothHomotopy, fun _ => rfl⟩

/-- Test (Davis–Kirk, Definition 6.43): `πₙ` of a one-point space is a single point, for every
`n`. Catalogue: ht-def-homotopy-groups-2. -/
theorem subsingleton_of_subsingleton (n : ℕ) {X : Type u} [TopologicalSpace X] [Subsingleton X]
    (x : X) : Subsingleton (HomotopyGroup (Fin n) X x) :=
  ⟨fun c d => Quotient.inductionOn₂ c d fun _ _ =>
    congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

end HomotopyGroup.Sanity

namespace RelHomotopyGroup.Sanity

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

/-- In `ℝ¹` the norm is the absolute value of the coordinate. -/
theorem norm_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Equal classes are homotopic through maps of triples. -/
theorem exact {f g : {f // IsPairMap n A a f}}
    (h : (Quot.mk _ f : RelHomotopyGroup n A a) = Quot.mk _ g) :
    HomotopicWith f.1 g.1 (IsPairMap n A a) :=
  (Equivalence.eqvGen_iff (r := fun f g : {f // IsPairMap n A a f} =>
    HomotopicWith f.1 g.1 (IsPairMap n A a)) ⟨fun f => HomotopicWith.refl _ f.2,
      fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩).1 (Quot.eqvGen_exact h)

/-- The basepoint `p = e₀` lies in `Dⁿ`. -/
theorem single_mem : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) ∈
    EuclideanSpace.closedUnitDisk n := by
  simp [EuclideanSpace.closedUnitDisk]

/-- Fails if the
boundary `Sⁿ⁻¹` is required to go to the basepoint (the absolute `πₙ(X, a)`), or if homotopies
are required to fix the boundary. Catalogue: ht-def-relative-homotopy-group. -/
theorem subsingleton_univ (a : (Set.univ : Set X)) :
    Subsingleton (RelHomotopyGroup n (Set.univ : Set X) a) := by
  have hp : ∀ t : ℝ, (1 - t) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) +
      t • EuclideanSpace.single 0 1 = EuclideanSpace.single 0 1 := by
    intro t; rw [← add_smul]; simp
  let c₀ : {f // IsPairMap n (Set.univ : Set X) a f} :=
    ⟨ContinuousMap.const _ (a : X), rfl, fun _ _ => Set.mem_univ _⟩
  have key : ∀ c : RelHomotopyGroup n (Set.univ : Set X) a, c = Quot.mk _ c₀ := by
    intro c
    refine Quot.ind (β := fun c => c = Quot.mk _ c₀) (fun f => ?_) c
    refine Quot.sound ⟨{
      toFun := fun q => f.1 ⟨(1 - (q.1 : ℝ)) • (q.2 : EuclideanSpace ℝ (Fin n)) +
        (q.1 : ℝ) • EuclideanSpace.single 0 1, (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
          q.2.2 single_mem (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)⟩
      continuous_toFun := f.1.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      map_zero_left := fun z => congrArg f.1 (Subtype.ext (by simp))
      map_one_left := fun z => (congrArg f.1 (Subtype.ext (by simp))).trans f.2.1
      prop' := fun t => ⟨?_, fun _ _ => Set.mem_univ _⟩ }⟩
    simp only [ContinuousMap.coe_mk, hp]
    exact f.2.1
  exact ⟨fun c d => (key c).trans (key d).symm⟩

/-- `{0, 1} ⊆ I`. -/
local notation "𝟚" => ({0, 1} : Set unitInterval)

/-- The basepoint `0 ∈ {0, 1}`. -/
def ends0 : 𝟚 := ⟨0, Or.inl rfl⟩

/-- Non-instance: `π₁(I, {0, 1}, 0)` has two elements, the classes of the constant map and of the
path from `1` to `0`, since the free end cannot leave the discrete set `{0, 1}`. Fails if
homotopies of maps of pairs are only required to be based.
Catalogue: ht-def-relative-homotopy-group. -/
theorem nontrivial_interval : Nontrivial (RelHomotopyGroup 1 𝟚 ends0) := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 1) => z 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
  have hb : ∀ z : EuclideanSpace.closedUnitDisk 1, |(z : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1 :=
    fun z => by
      rw [← norm_eq_abs]
      simpa [EuclideanSpace.closedUnitDisk] using z.2
  have hc' : Continuous fun z : EuclideanSpace.closedUnitDisk 1 =>
      (1 - (z : EuclideanSpace ℝ (Fin 1)) 0) / 2 :=
    (continuous_const.sub (hc.comp continuous_subtype_val)).div_const 2
  let lin : {f : C(EuclideanSpace.closedUnitDisk 1, unitInterval) // IsPairMap 1 𝟚 ends0 f} :=
    ⟨⟨fun z => ⟨(1 - (z : EuclideanSpace ℝ (Fin 1)) 0) / 2, Set.mem_Icc.2
        ⟨by linarith [(abs_le.1 (hb z)).1, (abs_le.1 (hb z)).2],
          by linarith [(abs_le.1 (hb z)).1, (abs_le.1 (hb z)).2]⟩⟩,
      hc'.subtype_mk _⟩,
      Subtype.ext (by simp [ends0]), fun z hz => by
        rw [norm_eq_abs] at hz
        rcases (abs_eq zero_le_one).1 hz with h | h
        · exact Set.mem_insert_iff.2 (Or.inl (Subtype.ext (by simp [h])))
        · exact Set.mem_insert_iff.2
            (Or.inr (Set.mem_singleton_iff.2 (Subtype.ext (by simp [h]))))⟩
  let cst : {f : C(EuclideanSpace.closedUnitDisk 1, unitInterval) // IsPairMap 1 𝟚 ends0 f} :=
    ⟨ContinuousMap.const _ 0, rfl, fun _ _ => Set.mem_insert_iff.2 (Or.inl rfl)⟩
  refine ⟨⟨Quot.mk _ lin, Quot.mk _ cst, fun h => ?_⟩⟩
  obtain ⟨H⟩ := exact h
  let q : EuclideanSpace.closedUnitDisk 1 := ⟨-EuclideanSpace.single 0 1, by
    simp [EuclideanSpace.closedUnitDisk]⟩
  have hq : ‖(q : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp [q]
  let g : unitInterval → ℝ := fun t => (H (t, q) : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp (H.continuous.comp (by fun_prop))
  have g0 : g 0 = 1 := by simp [g, lin, q]
  have g1 : g 1 = 0 := by simp [g, cst]
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hg
    (show (1 / 2 : ℝ) ∈ Set.Icc (g 1) (g 0) by
      rw [g0, g1]; exact Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  have hmem : H (t, q) ∈ 𝟚 := (H.prop' t).2 q hq
  rcases hmem with h0 | h1
  · have : g t = 0 := by simp [g, h0]
    linarith
  · have : g t = 1 := by simp [g, Set.mem_singleton_iff.1 h1]
    linarith

end RelHomotopyGroup.Sanity

namespace RelHomotopyGroup.SMulRel.Sanity

open RelHomotopyGroup.Sanity

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

/-- Every element of `π₁(A, a)` is the class of a loop. -/
theorem exists_mk {Y : Type u} [TopologicalSpace Y] {y : Y} (α : FundamentalGroup.Concat Y y) :
    ∃ l : Path y y, FundamentalGroup.Concat.mk l = α := by
  induction α using MulOpposite.rec' with
  | h p =>
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
    refine ⟨l, ?_⟩
    change MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = _
    rw [hl]

/-- The identity of `π₁(A, a)` fixes every class of `πₙ(X, A, a)`.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem one_smul (c : RelHomotopyGroup n A a) : SMulRel 1 c c :=
  Quot.ind (β := fun c => SMulRel 1 c c)
    (fun f => ⟨f, f, rfl, rfl, HomotopyWith.refl f.1 f.2.2, Path.refl a, rfl, fun _ => f.2.1⟩) c

/-- Every `α` fixes the class of the constant map at `a` (the boundary, and all of `Dⁿ`, moving
along a loop in `A`). Fails if the basepoint is required to stay at `a` during the homotopy.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem smul_const (α : FundamentalGroup.Concat A a) :
    SMulRel α (Quot.mk _ ⟨ContinuousMap.const _ (a : X), rfl, fun _ _ => a.2⟩ :
        RelHomotopyGroup n A a)
      (Quot.mk _ ⟨ContinuousMap.const _ (a : X), rfl, fun _ _ => a.2⟩) := by
  obtain ⟨l, rfl⟩ := exists_mk α
  exact ⟨_, _, rfl, rfl,
    { toHomotopy := (l.map continuous_subtype_val).toHomotopyConst
      prop' := fun t z _ => (l t).2 }, l, rfl, fun _ => rfl⟩

/-- The left-action law `(α * β) · c = α · (β · c)` in the field's product (first `α`, then `β`),
with the middle class given by different representatives. Fails for the right action (homotopy
from a representative of `c` to one of `α · c`).
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem mul_smul {α β : FundamentalGroup.Concat A a} {c d e : RelHomotopyGroup n A a}
    (h₁ : SMulRel β c d) (h₂ : SMulRel α d e) : SMulRel (α * β) c e := by
  obtain ⟨f, g, rfl, rfl, H₁, l₁, hl₁, hH₁⟩ := h₁
  obtain ⟨g', k, hg, rfl, H₂, l₂, hl₂, hH₂⟩ := h₂
  obtain ⟨G⟩ := exact hg
  let G' : HomotopyWith g'.1 g.1 fun h => ∀ z : EuclideanSpace.closedUnitDisk n,
      ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1 → h z ∈ A :=
    { toHomotopy := G.toHomotopy, prop' := fun t => (G.prop' t).2 }
  refine ⟨f, k, rfl, rfl, (H₂.trans G').trans H₁, (l₂.trans (Path.refl a)).trans l₁, ?_, ?_⟩
  · rw [← hl₁, ← hl₂, ← FundamentalGroup.Concat.mk_mul_mk, ← FundamentalGroup.Concat.mk_mul_mk,
      ← FundamentalGroup.Concat.one_eq_mk_refl, mul_one]
  · intro t
    rw [HomotopyWith.trans_apply, Path.trans_apply]
    split_ifs
    · rw [HomotopyWith.trans_apply, Path.trans_apply]
      split_ifs
      · exact hH₂ _
      · exact (G.prop' _).1
    · exact hH₁ _

/-- Over a discrete `A` the graph of the action is contained in the diagonal: every loop in `A` is
constant, so the homotopy in `SMulRel α c d` is a homotopy through maps of triples and `c = d`.
Fails for a relation that does not tie the two classes by such a homotopy (the full relation).
Catalogue: ht-def-n-simple-pair. -/
theorem eq_of_discreteTopology [DiscreteTopology A] {α : FundamentalGroup.Concat A a}
    {c d : RelHomotopyGroup n A a} (h : SMulRel α c d) : c = d := by
  obtain ⟨f, g, rfl, rfl, H, l, -, hH⟩ := h
  have hl : ∀ t, l t = a := fun t =>
    (PreconnectedSpace.constant inferInstance l.continuous (x := t) (y := 0)).trans l.source
  exact (Quot.sound ⟨{ toHomotopy := H.toHomotopy
                       prop' := fun t => ⟨(hH t).trans (congrArg Subtype.val (hl t)),
                         H.prop' t⟩ }⟩).symm

/-- Non-instance: on `π₁(I, {0, 1}, 0)`, which has two elements, `SMulRel` is not the full
relation. Fails for an always-true `SMulRel` (and with it an always-true `IsNSimplePair`).
Catalogue: ht-def-n-simple-pair. -/
theorem not_forall_interval :
    ¬ ∀ (α : FundamentalGroup.Concat ({0, 1} : Set unitInterval) ends0)
      (c d : RelHomotopyGroup 1 ({0, 1} : Set unitInterval) ends0), SMulRel α c d := fun h => by
  obtain ⟨c, d, hcd⟩ := nontrivial_interval.exists_pair_ne
  have : DiscreteTopology ({0, 1} : Set unitInterval) := inferInstance
  exact hcd (eq_of_discreteTopology (h 1 c d))

end RelHomotopyGroup.SMulRel.Sanity

namespace IsNSimplePair.Sanity

open RelHomotopyGroup.SMulRel.Sanity

variable {X : Type u} [TopologicalSpace X]

/-- Test (Davis–Kirk, Definition 6.64): `(X, A)` is `n`-simple when `A` is simply connected,
since then `π₁(A)` is trivial. Catalogue: ht-def-n-simple-pair. -/
theorem of_simplyConnected (n : ℕ) [NeZero n] (A : Set X) [SimplyConnectedSpace A] (a : A) :
    IsNSimplePair n A a := fun α c => by
  obtain rfl : α = 1 := MulOpposite.unop_injective (Subsingleton.elim _ _)
  exact one_smul c

/-- Degenerate case: `(X, X)` is `n`-simple for every `X`, although `π₁(X)` need not be trivial:
`πₙ(X, X)` is a point fixed by every `α`. Catalogue: ht-def-n-simple-pair. -/
theorem univ (n : ℕ) [NeZero n] (a : (Set.univ : Set X)) : IsNSimplePair n Set.univ a :=
  fun α c => by
    have := RelHomotopyGroup.Sanity.subsingleton_univ (n := n) a
    rw [Subsingleton.elim c (Quot.mk _ ⟨ContinuousMap.const _ (a : X), rfl, fun _ _ => a.2⟩)]
    exact smul_const α

end IsNSimplePair.Sanity

namespace IsNSimpleSpace.Sanity

open RelHomotopyGroup.SMulRel.Sanity

variable {Y : Type u} [TopologicalSpace Y]

/-- Test (Davis–Kirk, Definition 6.61): a simply connected space is `n`-simple for every `n`,
since the trivial group `π₁` acts trivially. Catalogue: ht-def-simple-space. -/
theorem of_simplyConnected (n : ℕ) [SimplyConnectedSpace Y] (y : Y) : IsNSimpleSpace n Y y :=
  fun α c => by
    obtain rfl : α = 1 := MulOpposite.unop_injective (Subsingleton.elim _ _)
    induction c using Quotient.inductionOn with
    | h γ => exact ⟨γ, γ, rfl, rfl, Homotopy.refl γ.1, Path.refl y, rfl, fun _ z hz => γ.2 z hz⟩

/-- Degenerate case: every based space is `0`-simple (`π₁` acts trivially on `π₀`). This checks
that trivial action is read in the intended sense; a stronger reading would fail here.
Catalogue: ht-def-simple-space. -/
theorem zero (y : Y) : IsNSimpleSpace 0 Y y := fun α c => by
  obtain ⟨l, hl⟩ := exists_mk α
  induction c using Quotient.inductionOn with
  | h γ =>
    exact ⟨γ, γ, rfl, rfl, Homotopy.refl γ.1, l, hl, fun _ z hz => by
      obtain ⟨i, -⟩ := hz
      exact i.elim0⟩

end IsNSimpleSpace.Sanity

namespace IsSimpleSpace.Sanity

variable {Y : Type u} [TopologicalSpace Y]

/-- Test (Davis–Kirk, Definition 6.61; Hatcher, p. 342): a simply connected space is simple.
Catalogue: ht-def-simple-space. -/
theorem of_simplyConnected [SimplyConnectedSpace Y] (y : Y) : IsSimpleSpace Y y :=
  fun n => IsNSimpleSpace.Sanity.of_simplyConnected n y

/-- A discrete space is simple at every point, although it is not path-connected (nor simply
connected unless it is a point): every loop is constant, so `α = 1`. Fails if simplicity asks for
path-connectedness (May's convention) rather than the definition's arbitrary based space.
Catalogue: ht-def-simple-space. -/
theorem of_discreteTopology [DiscreteTopology Y] (y : Y) : IsSimpleSpace Y y := by
  intro n α c
  obtain ⟨l, rfl⟩ := RelHomotopyGroup.SMulRel.Sanity.exists_mk α
  have hl : l = Path.refl y := Path.ext (funext fun t =>
    (PreconnectedSpace.constant inferInstance l.continuous (x := t) (y := 0)).trans l.source)
  subst hl
  induction c using Quotient.inductionOn with
  | h γ => exact ⟨γ, γ, rfl, rfl, Homotopy.refl γ.1, Path.refl y, rfl, fun _ z hz => γ.2 z hz⟩

end IsSimpleSpace.Sanity

namespace RelHomotopyGroup.Concrete.Sanity

/-- `nontrivial_interval` with its basepoint written out: `π₁(I, {0, 1}, 0)` has two elements.
Fails if homotopies of maps of pairs need only fix the basepoint, or if the boundary must go
to the basepoint: in both cases the straight-line homotopy in `I` joins every two classes.
Catalogue: ht-def-relative-homotopy-group. -/
theorem nontrivial_interval_zero :
    Nontrivial (RelHomotopyGroup 1 ({0, 1} : Set unitInterval) ⟨0, Or.inl rfl⟩) :=
  RelHomotopyGroup.Sanity.nontrivial_interval

/-- `not_forall_interval` with its basepoint written out: on `π₁(I, {0, 1}, 0)` the graph of the
action is not the full relation. Fails for an always-true `SMulRel`, and for one whose
homotopy may move the boundary out of `A` (where the straight-line homotopy relates all).
Catalogue: ht-def-n-simple-pair. -/
theorem not_forall_interval_zero :
    ¬ ∀ (α : FundamentalGroup.Concat ({0, 1} : Set unitInterval) ⟨0, Or.inl rfl⟩)
      (c d : RelHomotopyGroup 1 ({0, 1} : Set unitInterval) ⟨0, Or.inl rfl⟩),
      RelHomotopyGroup.SMulRel α c d :=
  RelHomotopyGroup.SMulRel.Sanity.not_forall_interval

/-- The pair `(I, {0, 1})` is `1`-simple: `π₁({0, 1}, 0)` is trivial, every loop in the discrete
`{0, 1}` being constant. Fails if trivial action is read as every `α` relating every two classes, since `π₁(I, {0, 1}, 0)` has two elements. Catalogue: ht-def-n-simple-pair. -/
theorem isNSimplePair_interval : IsNSimplePair 1 ({0, 1} : Set unitInterval) ⟨0, Or.inl rfl⟩ :=
  fun α c => by
    obtain ⟨l, rfl⟩ := RelHomotopyGroup.SMulRel.Sanity.exists_mk α
    have hl : l = Path.refl _ := Path.ext (funext fun t =>
      (PreconnectedSpace.constant inferInstance l.continuous (x := t) (y := 0)).trans l.source)
    subst hl
    rw [← FundamentalGroup.Concat.one_eq_mk_refl]
    exact RelHomotopyGroup.SMulRel.Sanity.one_smul c

/-- `Bool` is `0`-simple at `true`. Fails if trivial action is read as every `α` relating every two
classes: `π₀(Bool)` has two elements and `Bool` is discrete. Catalogue: ht-def-simple-space. -/
theorem isNSimpleSpace_zero_bool : IsNSimpleSpace 0 Bool true :=
  IsNSimpleSpace.Sanity.zero true

end RelHomotopyGroup.Concrete.Sanity

namespace RelHomotopyGroup.SMulRel.Winding.Sanity

/-- Test (Davis–Kirk, Theorem 6.63), the direction of the action: in `X = ℂ ∖ {0}` with
`A = S¹ ∪ {e}` and `a = 1`, let `α` be the class of the loop `t ↦ exp(2πit)` in `A`, `c` the class
of the radial path `f` from `e` to `1` (`D¹ = [-1, 1]`, `p = 1`), and `d` the class of `g`, the
same path turning once clockwise about `0`. Then `α · c = d`, by the homotopy from `g` to `f`
along which `p` runs through the loop. Fails if the homotopy is read from the representative of
`c` to the one of `d`, i.e. the right action: that relation holds for `α⁻¹`, which sends `c`
to the class turning once counterclockwise, and the winding number of the lift through `exp`
tells the two classes apart.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem smulRel_exp_loop :
    ∀ (a : ({z | Complex.normSq (z : ℂ) = 1 ∨ (z : ℂ) = Complex.exp 1} :
        Set {z : ℂ // z ≠ 0}))
      (l : Path a a) (f g : C(EuclideanSpace.closedUnitDisk 1, {z : ℂ // z ≠ 0}))
      (hf : RelHomotopyGroup.IsPairMap 1
        ({z | Complex.normSq (z : ℂ) = 1 ∨ (z : ℂ) = Complex.exp 1} : Set {z : ℂ // z ≠ 0}) a f)
      (hg : RelHomotopyGroup.IsPairMap 1
        ({z | Complex.normSq (z : ℂ) = 1 ∨ (z : ℂ) = Complex.exp 1} : Set {z : ℂ // z ≠ 0}) a g),
      ((a : {z : ℂ // z ≠ 0}) : ℂ) = 1 →
      (∀ t : unitInterval, ((l t : {z : ℂ // z ≠ 0}) : ℂ) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) →
      (∀ z, (f z : ℂ) = Complex.exp ((1 - (z : EuclideanSpace ℝ (Fin 1)) 0) / 2 : ℝ)) →
      (∀ z, (g z : ℂ) = Complex.exp (((1 - (z : EuclideanSpace ℝ (Fin 1)) 0) / 2 : ℝ) -
        (Real.pi * (1 + (z : EuclideanSpace ℝ (Fin 1)) 0) : ℝ) * Complex.I)) →
      RelHomotopyGroup.SMulRel (FundamentalGroup.Concat.mk l) (Quot.mk _ ⟨f, hf⟩)
        (Quot.mk _ ⟨g, hg⟩) := by
  intro a l f g hf hg ha hl hfe hge
  have hc : Continuous fun q : unitInterval × EuclideanSpace.closedUnitDisk 1 =>
      (q.2 : EuclideanSpace ℝ (Fin 1)) 0 :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).comp
      (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun q : unitInterval × EuclideanSpace.closedUnitDisk 1 => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨⟨f, hf⟩, ⟨g, hg⟩, rfl, rfl, ⟨{
    toFun := fun q => ⟨Complex.exp (((1 - (q.2 : EuclideanSpace ℝ (Fin 1)) 0) / 2 : ℝ) +
      (Real.pi * ((q.1 : ℝ) - 1) * (1 + (q.2 : EuclideanSpace ℝ (Fin 1)) 0) : ℝ) * Complex.I),
      Complex.exp_ne_zero _⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun z => Subtype.ext (by rw [hge]; push_cast; ring_nf)
    map_one_left := fun z => Subtype.ext (by rw [hfe]; push_cast; ring_nf)
    prop' := fun t z hz => by
      rw [RelHomotopyGroup.Sanity.norm_eq_abs] at hz
      rcases (abs_eq zero_le_one).1 hz with h | h
      · left
        simp only [ContinuousMap.coe_mk, h, sub_self, zero_div]
        rw [Complex.normSq_eq_norm_sq, Complex.ofReal_zero, zero_add,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      · right
        simp only [ContinuousMap.coe_mk, h]
        norm_num }, l, rfl, fun t => Subtype.ext ?_⟩⟩
  refine (Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩).trans (hl t).symm
  simp
  ring

end RelHomotopyGroup.SMulRel.Winding.Sanity

namespace RelHomotopyGroup.SMulRel.Direction.Sanity

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

/-- Reversing the homotopy and the loop: `[l] · c = d` gives `[l]⁻¹ · d = c`, with
`[l]⁻¹ = [l.symm]`. Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with.
-/
theorem mk_symm_of_mk {l : Path a a} {c d : RelHomotopyGroup n A a}
    (h : SMulRel (FundamentalGroup.Concat.mk l) c d) :
    SMulRel (FundamentalGroup.Concat.mk l.symm) d c := by
  obtain ⟨f, g, hf, hg, H, l', hl', hH⟩ := h
  exact ⟨g, f, hg, hf, H.symm, l'.symm, congrArg Inv.inv hl', fun t => hH (unitInterval.symm t)⟩

/-- Dictionary (Davis–Kirk, Theorem 6.63, the direction): `SMulRel (mk l) c d` iff
`SMulRel (mk l.symm) d c`, i.e. the field's `[l] · c = d` iff `[l]⁻¹ · d = c`. Davis–Kirk's
`u · [f] = [F(−, 1)]`, `F` running from `f` while `p` traces `l`, is the right-hand side with
`d = [f]`, `c = [F(−, 1)]`: their `u · [f]` is `u⁻¹ · [f]` here.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem mk_iff_mk_symm (l : Path a a) (c d : RelHomotopyGroup n A a) :
    SMulRel (FundamentalGroup.Concat.mk l) c d ↔
      SMulRel (FundamentalGroup.Concat.mk l.symm) d c := by
  refine ⟨mk_symm_of_mk, fun h => ?_⟩
  have h' := mk_symm_of_mk h
  rwa [Path.symm_symm] at h'

/-- The dictionary on classes: `α · c = d` iff `α⁻¹ · d = c`.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem iff_inv (α : FundamentalGroup.Concat A a) (c d : RelHomotopyGroup n A a) :
    SMulRel α c d ↔ SMulRel α⁻¹ d c := by
  obtain ⟨l, rfl⟩ := RelHomotopyGroup.SMulRel.Sanity.exists_mk α
  exact mk_iff_mk_symm l c d

/-- Davis–Kirk's `u · [f] = [F(−, 1)]` (Theorem 6.63, proof): for `F` running from `f` to `g`
through maps sending `Sⁿ⁻¹` into `A` while `p` traces `l`, the field's graph has `[l] · [g] = [f]`
and `[l]⁻¹ · [f] = [g]`: Davis–Kirk's `u · [f]` is `u⁻¹ · [f]` here. The proof fails for the
right action, under which `F` runs the other way.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem davisKirk (f g : {f // IsPairMap n A a f})
    (F : HomotopyWith f.1 g.1 fun h => ∀ z : EuclideanSpace.closedUnitDisk n,
      ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1 → h z ∈ A) (l : Path a a)
    (hF : ∀ t, F (t, ⟨EuclideanSpace.single 0 1, RelHomotopyGroup.Sanity.single_mem⟩) = l t) :
    SMulRel (FundamentalGroup.Concat.mk l) (Quot.mk _ g) (Quot.mk _ f) ∧
      SMulRel (FundamentalGroup.Concat.mk l)⁻¹ (Quot.mk _ f) (Quot.mk _ g) :=
  ⟨⟨g, f, rfl, rfl, F, l, rfl, hF⟩, (mk_iff_mk_symm l _ _).1 ⟨g, f, rfl, rfl, F, l, rfl, hF⟩⟩

/-- `IsNSimplePair` does not depend on the direction of the action: every `α` fixes every class
iff every `α⁻¹` does, i.e. iff Davis–Kirk's `u · [f] = [f]` for every `u` and `f`.
Catalogue: ht-def-n-simple-pair. -/
theorem isNSimplePair_iff_inv :
    IsNSimplePair n A a ↔
      ∀ (α : FundamentalGroup.Concat A a) (c : RelHomotopyGroup n A a), SMulRel α⁻¹ c c :=
  ⟨fun h α c => (iff_inv α c c).1 (h α c), fun h α c => (iff_inv α c c).2 (h α c)⟩

end RelHomotopyGroup.SMulRel.Direction.Sanity

namespace RelHomotopyGroup.SMulRel.Winding.Sanity

/-- The winding example of `smulRel_exp_loop` read in Davis–Kirk's direction: their `F` runs from
the clockwise path `g` to the radial path `f` while `p` traces `t ↦ exp(2πit)` of class `u`, so
Davis–Kirk's `u · [g] = [f]`; here it is `u⁻¹ · [g] = [f]`. Fails for the right action: the
homotopy from `g` to `f` would have `p` trace a loop of winding number `-1`, while the lift of
`f` through `exp` ends `2π` above the lift of `g`.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem smulRel_exp_loop_inv :
    ∀ (a : ({z | Complex.normSq (z : ℂ) = 1 ∨ (z : ℂ) = Complex.exp 1} :
        Set {z : ℂ // z ≠ 0}))
      (l : Path a a) (f g : C(EuclideanSpace.closedUnitDisk 1, {z : ℂ // z ≠ 0}))
      (hf : RelHomotopyGroup.IsPairMap 1
        ({z | Complex.normSq (z : ℂ) = 1 ∨ (z : ℂ) = Complex.exp 1} : Set {z : ℂ // z ≠ 0}) a f)
      (hg : RelHomotopyGroup.IsPairMap 1
        ({z | Complex.normSq (z : ℂ) = 1 ∨ (z : ℂ) = Complex.exp 1} : Set {z : ℂ // z ≠ 0}) a g),
      ((a : {z : ℂ // z ≠ 0}) : ℂ) = 1 →
      (∀ t : unitInterval, ((l t : {z : ℂ // z ≠ 0}) : ℂ) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) →
      (∀ z, (f z : ℂ) = Complex.exp ((1 - (z : EuclideanSpace ℝ (Fin 1)) 0) / 2 : ℝ)) →
      (∀ z, (g z : ℂ) = Complex.exp (((1 - (z : EuclideanSpace ℝ (Fin 1)) 0) / 2 : ℝ) -
        (Real.pi * (1 + (z : EuclideanSpace ℝ (Fin 1)) 0) : ℝ) * Complex.I)) →
      RelHomotopyGroup.SMulRel (FundamentalGroup.Concat.mk l)⁻¹ (Quot.mk _ ⟨g, hg⟩)
        (Quot.mk _ ⟨f, hf⟩) := by
  intro a l f g hf hg ha hl hfe hge
  exact (RelHomotopyGroup.SMulRel.Direction.Sanity.iff_inv _ _ _).1
    (smulRel_exp_loop a l f g hf hg ha hl hfe hge)

end RelHomotopyGroup.SMulRel.Winding.Sanity
