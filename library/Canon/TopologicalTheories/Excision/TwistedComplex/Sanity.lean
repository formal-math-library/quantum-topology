/-
Tests for the twisted singular instanton complex.
-/
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Tactic
import Canon.TopologicalTheories.Excision.SignClass.Sanity
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.InstantonFloer.Admissible.Orientation.PathOperators.Sanity
import Canon.InstantonFloer.Webs.Bifold.Sanity
import Canon.InstantonFloer.Webs.FloerComplex.Sanity
import Canon.Lemmas.TopologicalTheories.Excision.DolbeaultOrientations
import Canon.Lemmas.TopologicalTheories.Excision.EmptyLink
import Canon.Lemmas.TopologicalTheories.Excision.PathOperatorDolbeault
import Canon.Lemmas.TopologicalTheories.Excision.SpaceModel
import Canon.Lemmas.TopologicalTheories.Excision.SphereCircleMarking
import Canon.Lemmas.TopologicalTheories.Excision.TorusValue.Homology
import Canon.Lemmas.TopologicalTheories.Excision.TorusTurn
import Canon.Lemmas.TopologicalTheories.Excision.TrajectorySigns
import Canon.Lemmas.InstantonFloer.Webs.EmptyModel
import Canon.Lemmas.FloerApplications.Taubes.FramingReversal
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy
import Canon.Lemmas.InstantonFloer.Framing
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Boxes
import Canon.Lemmas.GaugeAnalysis.TwistedTorusClasses
import Canon.Lemmas.GaugeAnalysis.TwistedTorusDual
import Canon.Lemmas.GaugeAnalysis.TwistedTorusHalfTurn
import Canon.Lemmas.GaugeAnalysis.TwistedTorusLink
import Canon.Lemmas.GaugeAnalysis.TwistedTorusStabiliser
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.GaugeAnalysis.WebSphereCircleData
import Canon.Lemmas.GaugeAnalysis.WebValueGauge
import Canon.Lemmas.InstantonFloer.RelSignCocycle

/-!
# Tests for `I^ω(Y, K)^φ`

The manifold with no points has the homology `ℤ`: one point with two orientations.  Without a link
the field, the operators and the sections are those of admissible bundles, apart from the zero
order term of the complex linear end.  The field squares to minus one and makes the operator at
the complex end complex linear.  The circle times the sphere, twisted by a circle that meets each
sphere once, needs no perturbation: there is no flat connection, and the homology is zero.
As the charts of the data are convex, every singular bundle has frames over them.

On the twisted three-torus the classes decide whether the flat metric gives data.  The dual of a
torus makes the two flat connections one generator, and the homology is `ℤ`.  For the trivial group
it is `ℤ²`, two copies of the twisted one.

The complex linear operators differ from the source's `∂̄ + ∂̄*` by terms of order zero, and they
give the same complex orientations and the same signs of trajectories.
-/

noncomputable section

namespace FarTopology.Excision.TwistedComplexSanity

open scoped Manifold ContDiff
open Set
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.EmptyModel
open FarTopology.Excision.EmptyLink (emptyLink)
open SingularInstanton (Border relSign)

/-! ### Signed quotients -/

/-- A related pair gives elements that differ by the sign; a count that respects the relations
is given by its sums. -/
theorem signedQuotient_pair (ε : ℤ) (hε : IsUnit ε) :
    SignedQuotient.point (fun a b e => a = false ∧ b = true ∧ e = ε) false =
      ε • SignedQuotient.point (fun a b e => a = false ∧ b = true ∧ e = ε) true :=
  SignedQuotient.point_eq_zsmul ⟨rfl, rfl, rfl⟩ hε

/-- One trajectory with the sign `-1` counts as minus its end point. -/
theorem countHom_single :
    countHom (fun _ _ e => e = (1 : ℤ)) (fun _ _ e => e = (1 : ℤ))
        (fun (_ : Unit) (_ : Unit) (_ : Unit) σ => σ = (-1 : ℤ))
        (SignedQuotient.point _ ()) =
      -SignedQuotient.point (fun _ _ e => e = (1 : ℤ)) () := by
  have h1 : ∀ p : Unit, countValue (fun (_ _ : Unit) e => e = (1 : ℤ))
      (fun (_ : Unit) (_ : Unit) (_ : Unit) σ => σ = (-1 : ℤ)) p =
      -SignedQuotient.point (fun _ _ e => e = (1 : ℤ)) () := fun p => by
    have h : ∃! v : SignedQuotient (fun (_ _ : Unit) e => e = (1 : ℤ)),
        ∃ (q : Unit) (σ : ℤ), σ = -1 ∧ IsUnit σ ∧ v = σ • SignedQuotient.point _ q :=
      ⟨_, ⟨(), -1, rfl, isUnit_one.neg, rfl⟩, fun v ⟨q, σ, e, _, hv⟩ => by
        rw [hv, e]⟩
    rw [countValue, finsum_eq_single _ () fun x hx => absurd rfl hx, dif_pos h]
    obtain ⟨q, σ, e, -, hv⟩ := (Exists.choose_spec h).1
    exact hv.trans (by rw [e, neg_one_zsmul])
  rw [countHom_point fun p q e he _ => by rw [h1, he, one_zsmul], h1]

/-- The two orientations of one point, opposite to each other. -/
def opposite (a b : Bool) (e : ℤ) : Prop := e = if a = b then 1 else -1

/-- Two trajectories from that point to itself, each with its sign and with every orientation of
its start and of its end. -/
def twoTrajectories (ε : Bool → ℤ) (p x q : Bool) (σ : ℤ) : Prop :=
  σ = ε x * if p = q then 1 else -1

/-- The two orientations give opposite generators, and no multiple of one but zero vanishes. -/
theorem opposite_point (a b : Bool) :
    SignedQuotient.point opposite a =
        (if a = b then (1 : ℤ) else -1) • SignedQuotient.point opposite b ∧
      ∀ n : ℤ, n • SignedQuotient.point opposite a = 0 → n = 0 := by
  refine ⟨SignedQuotient.point_eq_zsmul rfl (by split_ifs <;> simp), fun n hn => ?_⟩
  let f : (Bool →₀ ℤ) →+ ℤ :=
    Finsupp.liftAddHom fun c => zmultiplesHom ℤ (if c = a then 1 else -1)
  have hf : signedRelations opposite ≤ f.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨p, q, e, rfl, -, rfl⟩
    cases a <;> cases p <;> cases q <;> simp [f]
  rw [SignedQuotient.point, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at hn
  simpa [f] using AddMonoidHom.mem_ker.1 (hf hn)

/-- **Two trajectories count with the sum of their signs**, whichever orientations of start and end
are used: two of one sign give twice the point and two of opposite signs cancel. -/
theorem countHom_two (ε : Bool → ℤ) (hε : ∀ x, IsUnit (ε x)) (p : Bool) :
    countHom opposite opposite (twoTrajectories ε) (SignedQuotient.point opposite p) =
      (ε true + ε false) • SignedQuotient.point opposite p := by
  have hv : ∀ p, countValue opposite (twoTrajectories ε) p =
      (ε true + ε false) • SignedQuotient.point opposite p := fun p => by
    have key : ∀ x q σ, twoTrajectories ε p x q σ →
        σ • SignedQuotient.point opposite q = ε x • SignedQuotient.point opposite p := by
      rintro x q σ rfl
      rw [(opposite_point p q).1, smul_smul]
    have h : ∀ x, ∃! v, ∃ q σ, twoTrajectories ε p x q σ ∧ IsUnit σ ∧
        v = σ • SignedQuotient.point opposite q := fun x =>
      ⟨ε x • SignedQuotient.point opposite p, ⟨p, ε x, by simp [twoTrajectories], hε x, rfl⟩,
        fun v ⟨q, σ, hN, _, hv⟩ => hv.trans (key x q σ hN)⟩
    rw [countValue, finsum_eq_sum_of_fintype, Fintype.sum_bool]
    simp only [dif_pos (h true), dif_pos (h false), add_zsmul]
    congr 1 <;>
    · obtain ⟨q, σ, hN, -, hv⟩ := (h _).choose_spec.1
      exact hv.trans (key _ q σ hN)
  rw [countHom_point (fun a b e he _ => by
    rw [hv, hv, (opposite_point a b).1, smul_comm, ← (show e = _ from he)]), hv]

/-- The count is `0` by default: one configuration with both signs counts nothing, and neither
do infinitely many. -/
theorem countValue_defaults :
    countValue (fun (_ _ : Unit) (_ : ℤ) => False)
        (fun (_ : Unit) (_ : Unit) (_ : Unit) σ => IsUnit (σ : ℤ)) () = 0 ∧
    countValue (fun (_ _ : Unit) (_ : ℤ) => False)
        (fun (_ : Unit) (_ : ℕ) (_ : Unit) σ => σ = (1 : ℤ)) () = 0 := by
  set R : Unit → Unit → ℤ → Prop := fun _ _ _ => False
  have hu : ∃! v : SignedQuotient R, ∃ (q : Unit) (σ : ℤ), σ = 1 ∧ IsUnit σ ∧
      v = σ • SignedQuotient.point R q :=
    ⟨_, ⟨(), 1, rfl, isUnit_one, rfl⟩, fun v ⟨q, σ, e, _, hv⟩ => by rw [hv, e]⟩
  have hc : hu.choose = SignedQuotient.point R () := by
    obtain ⟨q, σ, e, -, hv⟩ := (Exists.choose_spec hu).1
    exact hv.trans (by rw [e, one_zsmul])
  have hne : SignedQuotient.point R () + SignedQuotient.point R () ≠ 0 := fun e => by
    have hle : signedRelations R ≤ (Finsupp.liftAddHom fun _ : Unit => zmultiplesHom ℤ 1).ker :=
      (AddSubgroup.closure_le _).2 fun z ⟨_, _, _, hf, _, _⟩ => hf.elim
    simpa [SignedQuotient.point] using congrArg (QuotientAddGroup.lift _ _ hle) e
  refine ⟨?_, ?_⟩
  · refine finsum_eq_zero_of_forall_eq_zero fun x => dif_neg fun h => hne ?_
    have e := h.unique ⟨(), 1, isUnit_one, isUnit_one, (one_zsmul _).symm⟩
      ⟨(), -1, isUnit_one.neg, isUnit_one.neg, (neg_one_zsmul _).symm⟩
    rw [← eq_neg_iff_add_eq_zero]
    exact e
  · refine finsum_of_infinite_support ((infinite_univ (α := ℕ)).mono fun x _ => ?_)
    rw [Function.mem_support, dif_pos hu, hc]
    intro e
    exact hne (by rw [e, add_zero])

/-! ### The orientation by translation -/

/-- The shift of sequences to the left. -/
def shiftLeft (u : ℕ → ℝ) : ℕ → ℝ := fun n => u (n + 1)

/-- The border that reads the first term. -/
def firstTerm : Border (ℕ → ℝ) (ℕ → ℝ) :=
  ⟨0, 1, Fin.elim0, fun u _ => u 0, 0⟩

/-- The first term frames the shift of sequences. -/
theorem isFraming_firstTerm :
    firstTerm.IsFraming shiftLeft univ univ {fun u => u 0} := by
  have hs : ∀ (p : Fin firstTerm.m → ℝ), ∑ j, p j • firstTerm.ψ j = 0 := fun p =>
    Finset.sum_eq_zero fun j _ => (show Fin 0 from j).elim0
  have hM : ∀ (p : Fin firstTerm.m → ℝ), firstTerm.M.mulVec p = 0 := fun p =>
    Matrix.zero_mulVec p
  refine ⟨fun j => j.elim0, fun _ => rfl, fun u _ v _ => rfl, fun c u _ => rfl, fun f _ y => ?_⟩
  refine ⟨(fun n => n.casesOn (y ⟨0, Nat.one_pos⟩) f, fun _ => 0), ⟨mem_univ _, Prod.ext ?_ ?_⟩,
    fun x hx => ?_⟩
  · simp only [Border.extend, hs, add_zero]
    rfl
  · simp only [Border.extend, hM, add_zero]
    funext i
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    rfl
  · refine Prod.ext (funext fun n => ?_) (funext fun j => (show Fin 0 from j).elim0)
    have h := hx.2
    simp only [Border.extend, hs, hM, add_zero, Prod.mk.injEq] at h
    cases n with
    | zero => exact congrFun h.2 ⟨0, Nat.one_pos⟩
    | succ n => exact congrFun h.1 n

/-- The first term orients the kernel by the sequence that starts with one. -/
theorem isPositiveFraming_firstTerm :
    IsPositiveFraming firstTerm shiftLeft univ {fun u => u 0} (Pi.single 0 1) :=
  ⟨rfl, rfl, isFraming_firstTerm, fun _ => by simp [firstTerm, Border.Q]⟩

/-- It does not orient it by the opposite sequence. -/
theorem not_isPositiveFraming_neg :
    ¬ IsPositiveFraming firstTerm shiftLeft univ {fun u => u 0} (-Pi.single 0 1) := fun h => by
  have := h.2.2.2 (0 : Fin 1)
  simp [firstTerm, Border.Q] at this
  norm_num at this

/-! ### No points -/

/-- Data on the manifold with no points, for any group of classes. -/
abbrev voidTwisted (φ : AddSubgroup (signClasses NoPoints)) :
    TwistedFloerData emptyLink φ where
  bifold := ⟨baseAtlas, fun i => i.elim, nofun⟩
  isConvex i := i.elim
  metric := baseMetric
  invariantPerturbation := ⟨[], fun _ _ _ _ => by simp [Perturbation.eval]⟩
  isGood := baseData.isGood
  actsFreely _ _ _ _ i := i.elim
  field := ⟨nofun, nofun, nofun, nofun⟩

variable {φ : AddSubgroup (signClasses NoPoints)}

/-- Over no points every path of pairs is a section. -/
theorem sections_eq (P : BifoldBundle baseAtlas) :
    orientingSections P = ((⊤ : Submodule ℝ (PairPaths baseAtlas)) : Set (PairPaths baseAtlas)) := by
  refine eq_univ_of_forall fun u => ⟨fun t => ⟨⟨nofun, nofun, nofun, nofun⟩,
    ⟨nofun, nofun, nofun, nofun⟩⟩, nofun, ⟨1, one_pos, fun i => i.elim⟩, fun η hη i => i.elim⟩

/-- Over no points there is nothing to evaluate. -/
theorem pointEvaluations_eq : pointEvaluations baseAtlas = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, i, _⟩ => i.elim

/-- The empty border. -/
def emptyBorder : Border (PairPaths baseAtlas) (PairPaths baseAtlas) :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- Over no points the empty border frames every operator. -/
theorem isFraming_emptyBorder (D : PairPaths baseAtlas → PairPaths baseAtlas)
    (P : BifoldBundle baseAtlas) :
    emptyBorder.IsFraming D (orientingSections P) (orientingSections P)
      (pointEvaluations baseAtlas) := by
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun u _ v _ => funext fun i => i.elim0,
    fun c u _ => funext fun i => i.elim0, fun f _ y => ⟨(0, Fin.elim0), ⟨?_, ?_⟩, fun x _ => ?_⟩⟩
  · simp [sections_eq]
  · exact Prod.ext (funext fun _ => pair_eq _ _) (funext fun i => i.elim0)
  · exact Prod.ext (funext fun _ => pair_eq _ _) (funext fun i => i.elim0)

/-- A framing over the manifold with no points has no equations and no unknowns. -/
theorem size_eq_zero {D : PairPaths baseAtlas → PairPaths baseAtlas} {P : BifoldBundle baseAtlas}
    {b : Border (PairPaths baseAtlas) (PairPaths baseAtlas)}
    (h : b.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations baseAtlas)) :
    b.n = 0 ∧ b.m = 0 := by
  have hn : b.n = 0 := by
    by_contra hn
    have := h.2.1 ⟨0, Nat.pos_of_ne_zero hn⟩
    simp [pointEvaluations_eq] at this
  refine ⟨hn, ?_⟩
  by_contra hm
  obtain ⟨x, -, hu⟩ := h.2.2.2.2 0 (by simp [sections_eq]) 0
  have any : ∀ p : Fin b.m → ℝ, ((0 : PairPaths baseAtlas), p) = x := fun p =>
    hu _ ⟨by simp [sections_eq],
      Prod.ext (funext fun _ => pair_eq _ _) (funext fun i => (Fin.cast hn i).elim0)⟩
  have := congrFun (congrArg Prod.snd ((any 1).trans (any 0).symm)) ⟨0, Nat.pos_of_ne_zero hm⟩
  simp at this

/-- Two orientations over the manifold with no points agree. -/
theorem relSign_void {D : PairPaths baseAtlas → PairPaths baseAtlas} {P : BifoldBundle baseAtlas}
    {f g : Border (PairPaths baseAtlas) (PairPaths baseAtlas)}
    (hf : f.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations baseAtlas))
    (hg : g.IsFraming D (orientingSections P) (orientingSections P)
      (pointEvaluations baseAtlas)) :
    relSign D (orientingSections P) (orientingSections P) (pointEvaluations baseAtlas) f g = 1 := by
  obtain ⟨hfn, hfm⟩ := size_eq_zero hf
  obtain ⟨hgn, hgm⟩ := size_eq_zero hg
  rw [sections_eq] at hf hg ⊢
  rw [SingularInstanton.relSign_eq (U0 := ⊤) (T0 := ⊤)
    ⟨fun _ _ => funext fun _ => pair_eq _ _, fun _ _ => funext fun _ => pair_eq _ _⟩ hf hg (μ := 0) (ν := 0) (a := 0) (b := 0)
    (by omega) (by omega) (by omega) (by omega)]
  simp

/-- Over no points borders are carried to themselves. -/
theorem transport_void (e : PairPaths baseAtlas → PairPaths baseAtlas)
    (b : Border (PairPaths baseAtlas) (PairPaths baseAtlas)) : b.transport e e = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  have h1 : (fun j => e (ψ j)) = ψ := funext fun j => funext fun _ => pair_eq _ _
  have h2 : (fun u => Q (e u)) = Q := funext fun u => congrArg Q (funext fun _ => pair_eq _ _)
  simp only [Border.transport, h1, h2]
  rfl

/-- Over no points any two connections are isomorphic by anything. -/
theorem isTwistedIso_void (c c' : MarkedConnection baseAtlas univ ∅) (τ : FrameZeroForm baseAtlas) :
    IsTwistedIso φ c c' τ :=
  ⟨⟨nofun, nofun, nofun⟩, nofun, 0, φ.zero_mem, fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ =>
    ⟨fun _ _ _ _ => 1, fun p _ => p.1.elim, fun p _ => p.1.elim, fun p _ => p.1.elim⟩⟩⟩

/-- Over no points any two oriented points differ by the sign one. -/
theorem samePoint_void (p q : (voidTwisted φ).OrientedPoint) (ε : ℤ) :
    TwistedFloerData.SamePoint p q ε ↔ ε = 1 := by
  have e : ∀ τ : FrameZeroForm baseAtlas,
      p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r)) = p.framing :=
    fun τ => by
      rw [show (conjugateBy fun i r => star (τ i r)) = conjugateBy τ from
        funext fun u => funext fun _ => pair_eq _ _]
      exact transport_void _ _
  have hp : p.framing.IsFraming (endOperator (voidTwisted φ).field (voidTwisted φ).perturbation
      q.connection.spin q.connection.form) (orientingSections q.connection.bundle)
      (orientingSections q.connection.bundle) (pointEvaluations baseAtlas) := by
    have := p.isFraming
    rw [sections_eq] at this ⊢
    rwa [show endOperator (voidTwisted φ).field (voidTwisted φ).perturbation
        q.connection.spin q.connection.form =
      endOperator (voidTwisted φ).field (voidTwisted φ).perturbation
        p.connection.spin p.connection.form from funext fun u => funext fun _ => pair_eq _ _]
  constructor
  · rintro ⟨τ, -, rfl⟩
    rw [e]
    exact relSign_void hp q.isFraming
  · rintro rfl
    exact ⟨fun _ _ => 1, isTwistedIso_void _ _ _, by rw [e]; exact (relSign_void hp q.isFraming).symm⟩

/-- The oriented point of the manifold with no points. -/
def voidPoint (φ : AddSubgroup (signClasses NoPoints)) : (voidTwisted φ).OrientedPoint where
  point := ⟨marked 3 baseModel NoPoints no_point,
    (marked 3 baseModel NoPoints no_point).isConnection, nofun⟩
  framing := emptyBorder
  isFraming := isFraming_emptyBorder _ _

/-- On the manifold with no points a framing of an oriented point has no equations. -/
theorem orientedPoint_void_level (p : (voidTwisted φ).OrientedPoint) : p.framing.n = 0 :=
  (size_eq_zero p.isFraming).1

/-- The relations go to zero under the sum of the coefficients. -/
theorem relations_le_ker (φ : AddSubgroup (signClasses NoPoints)) :
    signedRelations (TwistedFloerData.SamePoint (a := voidTwisted φ)) ≤
      (Finsupp.liftAddHom fun _ : (voidTwisted φ).OrientedPoint => AddMonoidHom.id ℤ).ker := by
  refine (AddSubgroup.closure_le _).2 fun z hz => ?_
  obtain ⟨p, q, ε, h, -, rfl⟩ := hz
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, Finsupp.liftAddHom_apply_single,
    Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply, AddMonoidHom.id_apply,
    (samePoint_void p q ε).1 h, sub_self]

/-- The sum of the coefficients. -/
def total (φ : AddSubgroup (signClasses NoPoints)) : (voidTwisted φ).Chain →+ ℤ :=
  QuotientAddGroup.lift _ _ (relations_le_ker φ)

/-- An oriented point counts once. -/
theorem total_point (p : (voidTwisted φ).OrientedPoint) :
    total φ (SignedQuotient.point _ p) = 1 := by
  rw [total, SignedQuotient.point, QuotientAddGroup.lift_mk, Finsupp.liftAddHom_apply_single,
    AddMonoidHom.id_apply]

/-- A generator with a coefficient is that multiple of its class. -/
theorem single_eq_zsmul (p : (voidTwisted φ).OrientedPoint) (n : ℤ) :
    (QuotientAddGroup.mk (Finsupp.single p n) : (voidTwisted φ).Chain) =
      n • SignedQuotient.point _ p := by
  rw [SignedQuotient.point, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every chain is a multiple of one point. -/
theorem total_smul (x : (voidTwisted φ).Chain) :
    total φ x • SignedQuotient.point _ (voidPoint φ) = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ x => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [QuotientAddGroup.mk_add, map_add, add_zsmul, ha, hb]
  | single p n =>
    have hp := SignedQuotient.point_eq_zsmul ((samePoint_void p (voidPoint φ) 1).2 rfl) isUnit_one
    rw [one_zsmul] at hp
    rw [single_eq_zsmul, map_zsmul, total_point, smul_eq_mul, mul_one, hp]

/-- The chain group of the manifold with no points is infinite cyclic. -/
def chainEquiv (φ : AddSubgroup (signClasses NoPoints)) : (voidTwisted φ).Chain ≃+ ℤ where
  toFun := total φ
  invFun n := n • SignedQuotient.point _ (voidPoint φ)
  left_inv := total_smul
  right_inv n := by rw [map_zsmul, total_point, smul_eq_mul, mul_one]
  map_add' := map_add _

/-- Nothing leaves the point of the manifold with no points. -/
theorem differential_void' : (voidTwisted φ).differential = 0 := by
  have hv : ∀ p : (voidTwisted φ).OrientedPoint,
      countValue (TwistedFloerData.SamePoint (a := voidTwisted φ)) TwistedFloerData.IsIncidence p =
        0 := fun p => by
    refine finsum_eq_zero_of_forall_eq_zero fun O => dif_neg ?_
    rintro ⟨v, ⟨q, σ, ⟨B, -, -, -, -, ⟨k, m, z, -, hd, hz, -⟩, -⟩, -, -⟩, -⟩
    have hk : k = 0 := by
      by_contra h
      exact hz.ne_zero (⟨0, Nat.pos_of_ne_zero h⟩ : Fin k) (funext fun _ => pair_eq _ _)
    omega
  refine AddMonoidHom.ext fun z => ?_
  induction z using QuotientAddGroup.induction_on with
  | _ x => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p n =>
    have := countHom_point (R := TwistedFloerData.SamePoint (a := voidTwisted φ))
      (R' := TwistedFloerData.SamePoint) (N := TwistedFloerData.IsIncidence)
      (fun p q ε _ _ => by rw [hv, hv, zsmul_zero]) p
    rw [hv] at this
    show (voidTwisted φ).differential (QuotientAddGroup.mk (Finsupp.single p n)) = 0
    rw [single_eq_zsmul, map_zsmul]
    exact (congrArg (n • ·) this).trans (zsmul_zero n)

/-- The manifold with no points has the homology `ℤ`, as the source says. -/
theorem homology_void : Nonempty ((voidTwisted φ).homology ≃+ ℤ) := by
  have hk : (voidTwisted φ).differential.ker = ⊤ := by
    rw [differential_void']; exact AddMonoidHom.ker_zero
  have hr : (voidTwisted φ).differential.range.addSubgroupOf (voidTwisted φ).differential.ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    obtain ⟨y, hy⟩ := AddSubgroup.mem_addSubgroupOf.1 hx
    exact Subtype.ext (hy.symm.trans (by rw [differential_void']; rfl))
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq hr).trans QuotientAddGroup.quotientBot).trans
    (((AddEquiv.addSubgroupCongr hk).trans AddSubgroup.topEquiv).trans (chainEquiv φ))⟩

/-! ### Without a link -/

section NoLink

open InstantonFloer.Admissible (UnitField deformedHessian weightedSections evalForms switchTime
  restrictPair)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {w : Set M}
  {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A}

/-- A unit field on a manifold as a field on the bifold without singular set. -/
def ofUnitField (ξ : UnitField g) : OrbifoldField g :=
  ⟨ξ.toFun, ξ.contDiffOn_toFun, ξ.unit, ξ.fderiv_lift⟩

/-- Without a link every field is a unit field of the admissible theory. -/
theorem exists_unitField (ξ : OrbifoldField g) : ∃ η : UnitField g, ofUnitField η = ξ :=
  ⟨⟨ξ.toFun, ξ.contDiffOn_toFun, ξ.unit, ξ.fderiv_lift⟩, rfl⟩

/-- The complex structures agree. -/
theorem pairI_ofUnitField (ξ : UnitField g) (u : FramePair A) :
    (ofUnitField ξ).pairI u = ξ.pairI u :=
  rfl

variable (ξ : UnitField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (∅ ∪ w)))

/-- The operator of the admissible theory has the complex structure added at the complex end. -/
theorem homotopyHessian_add (s : ℝ) (B : FrameOneForm A) (u : FramePair A) :
    homotopyHessian (ofUnitField ξ) π L s B u + s • ξ.pairI u =
      deformedHessian ξ π L s B u := by
  rw [homotopyHessian, deformedHessian, pairI_ofUnitField, pairI_ofUnitField]

/-- The linearised operators agree. -/
theorem pathOperator_zero (B : ℝ → FrameOneForm A) (u : PairPaths A) :
    pathOperator (ofUnitField ξ) π L B (fun _ => 0) u =
      InstantonFloer.Admissible.pathOperator ξ π L B (fun _ => 0) u := by
  funext t
  simp only [pathOperator, InstantonFloer.Admissible.pathOperator, ← homotopyHessian_add]
  have z : (0 : ℝ) • ξ.pairI (u t) = 0 := by module
  rw [z, add_zero]
  rfl

/-- The sections, the evaluations and the motions of paths agree. -/
theorem sections_and_motions (P : BifoldBundle A) (τ : FrameZeroForm A) (c T r t : ℝ)
    (u : PairPaths A) (v : FramePair A) :
    orientingSections P = weightedSections P ∧ pointEvaluations A = evalForms A ∧
      translate c u = InstantonFloer.Admissible.shift c u ∧
      conjugateBy τ u = InstantonFloer.Admissible.conjugate τ u ∧
      restrictToCharts v = restrictPair v ∧
      TwistedFloerData.slideTime T r t = switchTime T r t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After the time `0` the operator of a critical connection is the linearised one. -/
theorem endOperator_of_nonneg (α : FrameOneForm A) (u : PairPaths A) {t : ℝ} (ht : 0 ≤ t) :
    endOperator (ofUnitField ξ) π L α u t =
      restrictToCharts (linearizedOperator g π L (fun _ => α) u t) := by
  have e : ∀ v, homotopyHessian (ofUnitField ξ) π L 0 α v = extendedHessian g π L α v := fun v => by
    rw [homotopyHessian]
    module
  simp [endOperator, pathOperator, linearizedOperator, timeDerivative, e,
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)]

/-- Before the time `-1` it is that of the parameter `1`. -/
theorem endOperator_of_le (α : FrameOneForm A) (u : PairPaths A) {t : ℝ} (ht : t ≤ -1) :
    endOperator (ofUnitField ξ) π L α u t =
      restrictToCharts (timeDerivative u t + homotopyHessian (ofUnitField ξ) π L 1 α (u t)) := by
  simp [endOperator, pathOperator, Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith)]

end NoLink

/-! ### Space -/

section Space

open SpaceModel
open InstantonFloer.Admissible.OrientationSanity (pairI_pairI_flat isLinearMap_pairI
  extendedHessian_neg)
open BifoldSanity BifoldConnectionSanity

/-- The field `∂/∂x₀` of space. -/
def axisField : OrbifoldField flatMetric :=
  ⟨axisDir, fun _ => contDiffOn_const, fun i x _ => unit_axisDir i x,
    fderiv_lift_smoothAtlas axisDir⟩

/-- The field that turns with `x₂`. -/
def turnField : OrbifoldField flatMetric :=
  ⟨turnDir, contDiffOn_turnDir, fun i x _ => unit_turnDir i x, fderiv_lift_smoothAtlas turnDir⟩

/-- For `ξ = ∂/∂x₀` the complex structure sends `(γ, b)` to `(-b₀, γ dx₀ - b₂ dx₁ + b₁ dx₂)`. -/
theorem pairI_axisField (u : FramePair (smoothAtlas 3)) (x : Coord 3) :
    (axisField.pairI u).1 () x = -u.2 () x 0 ∧ (axisField.pairI u).2 () x 0 = u.1 () x ∧
      (axisField.pairI u).2 () x 1 = -u.2 () x 2 ∧ (axisField.pairI u).2 () x 2 = u.2 () x 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [OrbifoldField.pairI, OrbifoldField.flat, axisField, axisDir, starTwo, gram_eq_one,
      Fin.sum_univ_three, zero_smul_end]

/-- The square of the complex structure is `-1`. -/
theorem pairI_sq (ξ : OrbifoldField flatMetric) (u : FramePair (smoothAtlas 3)) :
    ξ.pairI (ξ.pairI u) = -u := by
  obtain ⟨η, rfl⟩ := exists_unitField ξ
  exact pairI_pairI_flat η u

/-- At the parameter `1` the operator is complex linear. -/
theorem homotopyHessian_one_pairI (ξ : OrbifoldField flatMetric)
    (B : FrameOneForm (smoothAtlas 3)) (u : FramePair (smoothAtlas 3)) :
    homotopyHessian ξ noPerturbation trivialLift 1 B (ξ.pairI u) =
      ξ.pairI (homotopyHessian ξ noPerturbation trivialLift 1 B u) := by
  obtain ⟨η, rfl⟩ := exists_unitField ξ
  have hη := isLinearMap_pairI η
  have h : extendedHessian flatMetric noPerturbation trivialLift B (-u) =
      -extendedHessian flatMetric noPerturbation trivialLift B u := extendedHessian_neg B u
  simp only [homotopyHessian, pairI_ofUnitField, pairI_pairI_flat, hη.map_sub, hη.map_smul, h,
    hη.map_neg]
  module

/-- At `J dx₀` the field `∂/∂x₀` changes nothing in the direction `0`, for every parameter: the
section `J'` goes to `-[J, J']`, with nothing of order zero added. -/
theorem pathOperator_axisField (s : ℝ) :
    (pathOperator axisField noPerturbation trivialLift (fun _ => axisForm) (fun _ => s)
        (fun _ => sidePair) 0).2 () 0 0 =
      -(generator * sideGenerator - sideGenerator * generator) := by
  have hm : (0 : Coord 3) ∈ (smoothAtlas 3).domain () := mem_univ _
  have hI : axisField.pairI sidePair = (0, fun _ _ μ => if μ = 0 then sideGenerator else 0) := by
    refine Prod.ext ?_ ?_ <;> funext i x
    · simp [OrbifoldField.pairI, sidePair, smul_zero_end]
    · obtain ⟨⟩ := i
      funext μ
      fin_cases μ <;> simp [OrbifoldField.pairI, OrbifoldField.flat, axisField, axisDir, sidePair,
        starTwo, gram_eq_one, smul_zero_end, zero_smul_end]
  have e := (pairI_axisField (extendedHessian flatMetric noPerturbation trivialLift axisForm
    (axisField.pairI sidePair)) 0).2.1
  rw [hI, hessian_sideForm] at e
  simp [pathOperator, restrictToCharts, hm, timeDerivative, homotopyHessian, hI, hessian_sidePair,
    e]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- With the turning field and the parameter `1` the section `J` goes to `-J / 2` at the origin,
though the Hessian kills it. -/
theorem pathOperator_turnField :
    (pathOperator turnField noPerturbation trivialLift (fun _ => flatForm) (fun _ => 1)
        (fun _ => unitPair) 0).1 () 0 = -(1 / 2 : ℝ) • generator := by
  have hm : (0 : Coord 3) ∈ (smoothAtlas 3).domain () := mem_univ _
  have hI : turnField.pairI unitPair = (0, fun i x ν => turnDir i x ν • generator) := by
    refine Prod.ext ?_ ?_ <;> funext i x
    · simp [OrbifoldField.pairI, unitPair, smul_zero_end]
    · obtain ⟨⟩ := i
      funext μ
      fin_cases μ <;> simp [OrbifoldField.pairI, OrbifoldField.flat, turnField, turnDir, unitPair,
        starTwo, gram_eq_one, Fin.sum_univ_three, smul_zero_end]
  have e : (turnField.pairI (extendedHessian flatMetric noPerturbation trivialLift flatForm
      (turnField.pairI unitPair))).1 () (0 : Coord 3) = generator := by
    have h := hessian_turnForm
    rw [hI]
    generalize extendedHessian flatMetric noPerturbation trivialLift flatForm
      (0, fun i x ν => turnDir i x ν • generator) = z at h
    simp [OrbifoldField.pairI, turnField, turnDir, Fin.sum_univ_three, h, zero_smul_end]
  simp [pathOperator, restrictToCharts, hm, timeDerivative, homotopyHessian, hessian_unitPair,
    e]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The end operator of that field is `-J / 2` early and zero late. -/
theorem endOperator_turnField :
    (endOperator turnField noPerturbation trivialLift flatForm (fun _ => unitPair) (-2)).1 () 0 =
        -(1 / 2 : ℝ) • generator ∧
      (endOperator turnField noPerturbation trivialLift flatForm (fun _ => unitPair) 2).1 () 0 =
        0 := by
  have h := pathOperator_turnField
  have hm : (0 : Coord 3) ∈ (smoothAtlas 3).domain () := mem_univ _
  simp [pathOperator, restrictToCharts, hm, timeDerivative] at h
  refine ⟨?_, ?_⟩
  · simp [endOperator, pathOperator, restrictToCharts, hm, timeDerivative, h,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
  · simp [endOperator, pathOperator, restrictToCharts, timeDerivative, homotopyHessian,
      hessian_unitPair, zero_smul_end,
      Real.smoothTransition.zero_of_nonpos (show (-2 : ℝ) ≤ 0 by norm_num)]

/-- The time derivative counts positively: at the product connection, where the Hessian kills the
section `J`, the path `t ↦ (t + 1) J` goes to its velocity `J`. -/
theorem pathOperator_growingPath :
    (pathOperator axisField noPerturbation trivialLift (fun _ => flatForm) (fun _ => 0)
        (fun t => (fun _ _ => (t + 1) • generator, 0)) 0).1 () 0 = generator := by
  have hm : (0 : Coord 3) ∈ (smoothAtlas 3).domain () := mem_univ _
  have hd : deriv (fun s : ℝ => (s + 1) • generator) 0 = generator := by
    have h := ((hasDerivAt_id (0 : ℝ)).add_const 1).smul_const generator
    exact h.deriv.trans (one_smul ℝ generator)
  have hu : ((fun _ _ => ((0 : ℝ) + 1) • generator, 0) : FramePair (smoothAtlas 3)) = unitPair := by
    rw [zero_add, one_smul]
    rfl
  have h0 : homotopyHessian axisField noPerturbation trivialLift 0 flatForm unitPair = 0 := by
    rw [homotopyHessian, hessian_unitPair]
    module
  simp only [pathOperator, restrictToCharts, hm, if_true, hu, h0, add_zero]
  exact hd

/-- A path that grows at unit rate has unit velocity, at the time `0` too. -/
theorem velocity_linear :
    (velocity (A := smoothAtlas 3) (fun s _ _ μ => if μ = 0 then (s + 1) • generator else 0)
        0).2 () 0 0 = generator := by
  have h : HasDerivAt (fun s : ℝ => (s + 1) • generator) ((1 : ℝ) • generator) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add_const 1).smul_const generator
  have e : (1 : ℝ) • generator = generator := one_smul ℝ generator
  rw [e] at h
  simpa [velocity] using h.deriv

/-- The sliding time runs from late to early. -/
theorem slideTime_ends :
    TwistedFloerData.slideTime 1 0 0 = -1 ∧ TwistedFloerData.slideTime 1 1 0 = 1 := by
  norm_num [TwistedFloerData.slideTime]

/-- A field that jumps is no field of the bifold. -/
theorem not_exists_field_rough : ¬ ∃ ξ : OrbifoldField flatMetric, ξ.toFun = roughDir := by
  rintro ⟨ξ, h⟩
  exact InstantonFloer.Admissible.OrientationSanity.not_exists_rough
    ⟨⟨ξ.toFun, ξ.contDiffOn_toFun, ξ.unit, ξ.fderiv_lift⟩, h⟩

/-- Two charts of one point see one vector. -/
theorem not_exists_field_split : ¬ ∃ ξ : OrbifoldField twoChartMetric, ξ.toFun = splitDir := by
  rintro ⟨ξ, h⟩
  have hl : doubleAtlas.IsLift true false univ id :=
    ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩
  have := congrArg (fun y : Coord 3 => y 0) (ξ.fderiv_lift true false univ id hl 0 (mem_univ _))
  rw [h, fderiv_id] at this
  simp [splitDir] at this

/-- The field along the singular line. -/
theorem exists_field_tangent : ∃ ξ : OrbifoldField lineMetric,
    ξ.toFun = fun _ _ => EuclideanSpace.single 0 1 := by
  refine ⟨⟨fun _ _ => EuclideanSpace.single 0 1, fun _ => contDiffOn_const,
    fun _ _ _ => ?_, fun i j U ψ hl r hr => ?_⟩, rfl⟩
  · show ∑ μ, ∑ ν, (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * _ * _ = 1
    simp [Matrix.one_apply]
  · have hl' : lineAtlas.IsLift () () U ψ := hl
    obtain ⟨hU, -, -, hψ, -⟩ := id hl'
    have hc : ContinuousOn (fun q => fderiv ℝ ψ q (EuclideanSpace.single 0 1)) U :=
      (hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
    refine Set.EqOn.of_subset_closure (s := U ∩ {r : Coord 3 | ¬ (r 1 = 0 ∧ r 2 = 0)}) ?_ hc
      continuousOn_const inter_subset_left
      (hU.inter_closure.trans' (by rw [dense_offAxis.closure_eq]; simp)) hr
    rintro q ⟨hq, hqf⟩
    rcases lineAtlas_lift_eventually hl' hq hqf with e | e
    · simp [e.fderiv_eq]
    · have := congrArg (fun J : Matrix (Fin 3) (Fin 3) ℝ => fun a => J a 0) (jacobian_turn q)
      refine coord_ext fun k => ?_
      have hk := congrFun this k
      simp only [jacobian, Matrix.of_apply] at hk
      show fderiv ℝ ψ q _ k = _
      rw [e.fderiv_eq, hk]
      fin_cases k <;> simp [Matrix.diagonal]

/-- No field crosses the singular line: the local group turns it over. -/
theorem not_exists_field_normal : ¬ ∃ ξ : OrbifoldField lineMetric,
    ξ.toFun = fun _ _ => EuclideanSpace.single 1 1 := by
  rintro ⟨ξ, h⟩
  have hl : lineAtlas.IsLift () () univ (signAct turn) :=
    ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _,
      contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)).contDiffOn),
      fun r _ => ((square_eq_iff r _).2 (Or.inr rfl)).symm⟩
  have := congrArg (fun y : Coord 3 => y 1) (ξ.fderiv_lift () () univ _ hl 0 (mem_univ _))
  have hk := congrFun (congrFun (jacobian_turn (0 : Coord 3)) 1) 1
  simp only [jacobian, Matrix.of_apply] at hk
  rw [h] at this
  simp only [hk] at this
  norm_num at this

/-- The identity chart is a positive orbifold structure on space. -/
def spacePositive : PositiveAtlas spaceOrientation (∅ : Set (Coord 3)) :=
  ⟨smoothAtlas 3, fun _ x _ => frameSign_chart x, isOriented_space⟩

/-- It is none for the reversed orientation. -/
theorem not_exists_reversed_atlas :
    ¬ ∃ P : PositiveAtlas (-spaceOrientation) (∅ : Set (Coord 3)), P.atlas = smoothAtlas 3 := by
  rintro ⟨⟨A, hP, _⟩, rfl⟩
  have := hP () 0 ⟨mem_univ _, isFree_empty _⟩
  rw [frameSign_chart_neg] at this
  norm_num at this

/-- A constant rotation of the frames of space. -/
def constantTurn : FrameZeroForm (smoothAtlas 3) := fun _ _ => rotation Real.pi

/-- It is an automorphism of the product connection, with obstruction zero. -/
theorem isTwistedIso_constantTurn :
    IsTwistedIso (⊥ : AddSubgroup (signClasses (Coord 3))) FloerComplexSanity.productMarked FloerComplexSanity.productMarked
      constantTurn := by
  refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => isRotation_rotation _, fun i j x y _ _ _ => ?_⟩,
    fun i x _ μ => ?_, 0, rfl, fun N _ _ => ⟨fun _ _ _ _ => rfl, fun _ => ?_⟩⟩
  · show (1 : End3) * rotation Real.pi = rotation Real.pi * 1
    rw [one_mul, mul_one]
  · have e : FloerComplexSanity.productMarked.form i x μ = 0 := by
      show FloerComplexSanity.constForm 0 i x μ = 0
      fin_cases μ <;> simp [FloerComplexSanity.constForm, zero_smul_end]
    rw [e, show pderiv μ (constantTurn i) x = 0 from pderiv_constant μ (rotation Real.pi) x,
      sub_zero]
    exact (zero_mul _).trans (mul_zero _).symm
  · refine ⟨fun _ _ _ _ => CircleModel.halfAngle Real.pi, fun p _ q _ x _ y _ _ _ => ?_, ?_,
      fun _ _ _ _ _ _ _ => continuousOn_const⟩
    · show LiftsRotation _ ((1 : End3) * rotation Real.pi)
      rw [one_mul]
      exact CircleModel.liftsRotation_halfAngle _
    · intro p _ p' _ q _ q' _ x _ x' _ y _ y' _ _ _ _ _
      show CircleModel.halfAngle Real.pi * 1 = 1 * CircleModel.halfAngle Real.pi
      rw [one_mul, mul_one]

/-- On space with the product connection no group acts freely, as the connection is reducible. -/
theorem not_actsFreely (φ : AddSubgroup (signClasses (Coord 3))) :
    ¬ ActsFreely φ flatMetric noPerturbation := by
  intro h
  obtain ⟨h1, h2, s, hs, h3⟩ := isTwistedIso_constantTurn
  have := h FloerComplexSanity.productMarked constantTurn
    (FloerComplexSanity.constForm_mem_criticalForms 0)
    ⟨h1, h2, s, (AddSubgroup.mem_bot.1 hs).symm ▸ φ.zero_mem, h3⟩ () 0 (mem_univ _)
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 1) this
  simp [constantTurn, FlatModel.rotation, ofMatrix_apply] at this
  norm_num at this

open InstantonFloer.Admissible (TorusModel.atlas TorusModel.metric TorusModel.Torus) in
open GaugeAnalysis.TwistedTorus in
/-- The classes decide freeness on the twisted three-torus: with no class it holds, and any group
that has the winding of the second coordinate loses it, through the half turn of the frames. -/
theorem actsFreely_class :
    ActsFreely ⊥ TorusModel.metric ([] : Perturbation TorusModel.atlas univ dualCircle) ∧
      ∀ φ : AddSubgroup (signClasses TorusModel.Torus), secondClass ∈ φ →
        ¬ ActsFreely φ TorusModel.metric ([] : Perturbation TorusModel.atlas univ dualCircle) := by
  constructor
  · intro c τ hc hτ i x hx
    exact eq_one_of_isTwistedIso_bot c hc hτ i hx
  · intro φ hφ hfree
    exact turn_one_zero_ne_one
      (hfree circleConnection halfTurn circleConnection_nondegenerate.1
        (isTwistedIso_halfTurn hφ) _ 0 (InstantonFloer.Admissible.TorusModel.self_mem_domain 0))

/-- The orientation operators act on sections that decay only towards `+∞`: the section that is
constant for early times is one, those that grow exponentially towards `-∞` or are constant for
late times are none. -/
theorem orientingSections_space :
    InstantonFloer.Admissible.OrientationSanity.fadingPath ∈ orientingSections trivialBundle ∧
      InstantonFloer.Admissible.OrientationSanity.growingPath ∉ orientingSections trivialBundle ∧
      (fun _ => InstantonWeb.FloerComplexSanity.constPair) ∉ orientingSections trivialBundle :=
  ⟨InstantonFloer.Admissible.OrientationSanity.fadingPath_mem,
    InstantonFloer.Admissible.OrientationSanity.growingPath_notMem,
    InstantonFloer.Admissible.OrientationSanity.constPath_notMem⟩

end Space

/-- The critical points are those of the data read as data of a marked bifold. -/
theorem criticalPoint_eq {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) :
    a.CriticalPoint = (⟨a.atlas, a.bifold.isOriented, a.isConvex, a.metric, a.perturbation,
        a.isGood⟩ : InstantonWeb.FloerData (𝓡 3) X.link univ X.curve).CriticalPoint :=
  rfl

/-- The connection of an oriented point is critical. -/
theorem connection_mem_criticalSet {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} (p : a.OrientedPoint) :
    p.connection.form ∈ criticalForms a.metric a.perturbation p.connection.spin :=
  p.point.2

/-- The perturbation of data takes one value on connections that are one point of the quotient. -/
theorem eval_eq_of_isTwistedIso {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) {c c' : MarkedConnection a.atlas univ X.curve}
    {τ : FrameZeroForm a.atlas} (h : IsTwistedIso φ c c' τ) :
    a.perturbation.eval c.spin c.form = a.perturbation.eval c'.spin c'.form :=
  a.invariantPerturbation.2 c c' τ h

/-- A perturbation need not descend to the quotient: on the three-torus the spin holonomy around
a circle tells apart two connections that are one point for the dual of a torus. -/
theorem not_isInvariant_loopPerturbation :
    ¬ IsInvariantPerturbation (dualClasses TorusTurn.firstTorus) TorusTurn.loopPerturbation :=
  fun h => TorusTurn.eval_loopPerturbation_ne (h _ _ _ TorusTurn.isTwistedIso_turn)

/-- The trace of an endomorphism of the frames. -/
def frameTrace : End3 →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ _).comp (ContinuousLinearMap.coeLM ℝ)

/-- The trace does not change under a rotation of the frames. -/
theorem frameTrace_conj {T : End3} (hT : star T * T = 1) (a : End3) :
    frameTrace (T * a * star T) = frameTrace a := by
  show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ((T.toLinearMap * a.toLinearMap) *
    (star T).toLinearMap) = LinearMap.trace ℝ _ a.toLinearMap
  rw [LinearMap.trace_mul_comm, ← mul_assoc,
    show (star T).toLinearMap * T.toLinearMap = 1 from congrArg ContinuousLinearMap.toLinearMap hT,
    one_mul]

/-- A map of the frames with a lift preserves lengths. -/
theorem star_mul_of_lifts {g : Quaternion ℝ} {T : End3} (h : LiftsRotation g T) : star T * T = 1 := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).1 fun v => ?_
  have hn : ∀ z : EuclideanSpace ℝ (Fin 3), ‖imQuaternion z‖ = ‖z‖ := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_three]
    simp [im_re, im_imI, im_imJ, im_imK]
  rw [← hn, h.2, norm_mul, norm_mul, norm_star, h.1, one_mul, mul_one, hn]

/-- The trace of the holonomy of the frames around the first circle of the torus. -/
def frameDatum : CylinderDatum TorusTurn.torusAtlas univ ∅ :=
  { TorusTurn.loopDatum with
    marked := fun _ => false
    h := fun p => frameTrace (p.2 ⟨0, Nat.one_pos⟩)
    marked_q := fun _ _ _ h => Bool.noConfusion h
    contDiff_h := frameTrace.toContinuousLinearMap.contDiff.comp
      ((contDiff_apply ℝ End3 _).comp contDiff_snd)
    invariant_h := fun g R hg _ _ => frameTrace_conj (star_mul_of_lifts hg) _ }

/-- The trace of the frame holonomy descends to the quotient by every group of classes, and is
not a constant function of the holonomy. -/
theorem isInvariant_frameDatum :
    (∀ φ, IsInvariantPerturbation φ ([((1 : ℝ), frameDatum)] : Perturbation _ univ ∅)) ∧
      frameDatum.h (fun _ => 1, fun _ => 1) ≠ frameDatum.h (fun _ => 1, fun _ => 0) := by
  refine ⟨fun φ c c' τ h => ?_, ?_⟩
  · simp only [Perturbation.eval, List.map_cons, List.map_nil]
    rw [FrameHolonomy.eval_eq_of_carries frameDatum (fun _ => rfl)
      (fun T hT v => frameTrace_conj hT.1 _) c.spin c'.spin h.1 h.2.1]
  · show frameTrace 1 ≠ frameTrace 0
    rw [map_zero, show frameTrace 1 = 3 from (LinearMap.trace_one ℝ _).trans (by simp)]
    norm_num

/-- Invariant perturbations add, and descend to every coarser quotient. -/
theorem isInvariant_append {φ φ' : AddSubgroup (signClasses TorusModel.Torus)} (hφ : φ' ≤ φ)
    {π π' : List (ℝ × CylinderDatum TorusTurn.torusAtlas univ (∅ : Set TorusModel.Torus))}
    (h : IsInvariantPerturbation φ (π : Perturbation _ univ ∅))
    (h' : IsInvariantPerturbation φ (π' : Perturbation _ univ ∅)) :
    IsInvariantPerturbation φ' ((π ++ π') : Perturbation _ univ ∅) := by
  rintro c c' τ ⟨h1, h2, s, hs, h3⟩
  have e := congrArg₂ (· + ·) (h c c' τ ⟨h1, h2, s, hφ hs, h3⟩) (h' c c' τ ⟨h1, h2, s, hφ hs, h3⟩)
  simpa [Perturbation.eval] using e

/-- The empty perturbation descends to every quotient. -/
theorem isInvariant_nil (φ : AddSubgroup (signClasses TorusModel.Torus)) :
    IsInvariantPerturbation (w := (∅ : Set TorusModel.Torus)) (A := TorusTurn.torusAtlas) φ [] :=
  fun _ _ _ _ => by simp [Perturbation.eval]


/-- **For the trivial group every perturbation descends**: an isomorphism of determinant one
carries the values of the cylinder functions along.  So invariance depends on the group, as the
loop perturbation shows. -/
theorem isInvariant_bot {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
    (π : Perturbation A univ w) : IsInvariantPerturbation (⊥ : AddSubgroup (signClasses Y)) π := by
  intro c c' τ h
  have hR := GaugeAnalysis.MarkedExamples.isOpen_range c.spin
  obtain ⟨hb, hc, hL⟩ := (SignClassSanity.isTwistedIso_bot hR c c' τ).1 h
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [GaugeAnalysis.eval_eq_of_isBundleIso hb hc c.isConnection c'.isConnection hR hL
    fun k hk t y hy => ⟨mem_univ _, fun hm =>
      hm.elim (e.2.regular_q k t y hy) (e.2.marked_q k t y hk hy).2⟩]

/-! ### Cycles modulo boundaries -/

/-- Doubling on `ℤ/4` has the cycles `0, 2`, and both are boundaries. -/
theorem subsingleton_doubling_homology :
    Subsingleton (cyclesModBoundaries (nsmulAddMonoidHom 2 : ZMod 4 →+ ZMod 4)) := by
  refine ⟨fun x y => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | _ x => ?_
  induction y using QuotientAddGroup.induction_on with
  | _ y => ?_
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  have h : ∀ z : ZMod 4, 2 • z = 0 → ∃ u : ZMod 4, 2 • u = z := by decide
  exact h _ (AddMonoidHom.mem_ker.1 (-x + y).2)

/-- The zero differential on `ℤ/2` has the class of `1`, which is not zero. -/
theorem nontrivial_zero_homology :
    Nontrivial (cyclesModBoundaries (0 : ZMod 2 →+ ZMod 2)) := by
  refine ⟨QuotientAddGroup.mk ⟨1, rfl⟩, QuotientAddGroup.mk 0, fun h => ?_⟩
  obtain ⟨u, hu⟩ := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h)
  simp at hu

open CategoryTheory in
/-- **Agreement with Mathlib.** Where the square of the differential is zero, the homology is that
of Mathlib's short complex `C → C → C` with the differential as both maps. -/
theorem nonempty_iso_shortComplex_homology {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) (h : a.differential.comp a.differential = 0) :
    Nonempty (a.homology ≅ (ShortComplex.mk (AddCommGrpCat.ofHom a.differential)
      (AddCommGrpCat.ofHom a.differential) (AddCommGrpCat.hom_ext h)).homology) := by
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq ?_).toAddCommGrpIso ≪≫
    (ShortComplex.abHomologyIso _).symm⟩
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩, fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩⟩

/-- The homology is the cycles, two of which have one class exactly when they differ by a
boundary; a boundary that is a cycle has class zero. -/
theorem exists_classMap {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) :
    ∃ π : a.differential.ker →+ a.homology, Function.Surjective π ∧
      ∀ z z', π z = π z' ↔ ∃ y, a.differential y = z'.1 - z.1 :=
  ⟨QuotientAddGroup.mk' _, QuotientAddGroup.mk'_surjective _, fun z z' => by
    refine (QuotientAddGroup.eq.trans AddSubgroup.mem_addSubgroupOf).trans ?_
    rw [AddMonoidHom.mem_range]
    simp [neg_add_eq_sub]⟩

/-! ### Orientations of one critical connection -/

/-- The identity of a marked connection is an isomorphism for every group. -/
theorem isTwistedIso_refl {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K} (φ : AddSubgroup (signClasses Y))
    (c : MarkedConnection A univ w) : IsTwistedIso φ c c fun _ _ => 1 := by
  refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => isRotation_one, fun i j x y _ _ _ => ?_⟩,
    fun i x _ μ => ?_, 0, zero_mem φ, fun N _ _ => ⟨fun _ _ _ _ => rfl, fun _ => ?_⟩⟩
  · rw [mul_one, one_mul]
  · rw [pderiv, fderiv_fun_const, Pi.zero_apply]
    simp
  · refine ⟨c.spin.lift, fun p hp q hq x hx y hy e _ => ?_,
      fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' _ => ?_,
      fun p hp q hq U ψ hl => (c.spin.continuousOn_lift p hp q hq U ψ hl).mono
        fun r hr => ⟨hr.1, hr.2.1⟩⟩
    · rw [mul_one]
      exact c.spin.liftsRotation p hp q hq x hx y hy e
    · rw [c.spin.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e''),
        c.spin.lift_comp p hp q hq q' hq' x hx y hy y' hy' e' (e'.symm.trans e'')]

/-- Two framings of one critical connection give one class, up to their relative sign. -/
theorem point_eq_of_framings {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} {p q : a.OrientedPoint} (h : p.point = q.point) {ε : ℤ}
    (hε : IsUnit ε) (e : ε = relSign (endOperator a.field a.perturbation q.connection.spin
      q.connection.form) (orientingSections q.connection.bundle)
      (orientingSections q.connection.bundle) (pointEvaluations a.atlas) p.framing q.framing) :
    SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) p =
      ε • SignedQuotient.point _ q := by
  refine SignedQuotient.point_eq_zsmul ⟨fun _ _ => 1, ?_, ?_⟩ hε
  · rw [show p.connection = q.connection from congrArg Subtype.val h]
    exact isTwistedIso_refl φ _
  · have hc : (conjugateBy fun (_ : a.atlas.Index) (_ : Coord 3) => (1 : End3)) = id :=
      funext fun u => funext fun t => by simp [conjugateBy, star_one]
    simp only [star_one, hc]
    exact e

/-- Isomorphic critical connections give one generator, up to the sign that compares the carried
framing with the other. -/
theorem point_eq_of_isTwistedIso {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} {p q : a.OrientedPoint} {τ : FrameZeroForm a.atlas}
    (h : IsTwistedIso φ p.connection q.connection τ) {ε : ℤ} (hε : IsUnit ε)
    (e : ε = relSign (endOperator a.field a.perturbation q.connection.spin q.connection.form)
      (orientingSections q.connection.bundle) (orientingSections q.connection.bundle)
      (pointEvaluations a.atlas)
      (p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))) q.framing) :
    SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) p =
      ε • SignedQuotient.point _ q :=
  SignedQuotient.point_eq_zsmul ⟨τ, h, e⟩ hε

/-- Oriented points over connections that no sequence of isomorphisms of the enlarged group joins
give different elements, whatever their framings: their counts mod 2 differ. -/
theorem point_ne_of_not_isTwistedIso {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} {p q : a.OrientedPoint}
    (h : ¬ Relation.EqvGen
      (fun r s : a.OrientedPoint => ∃ τ, IsTwistedIso φ r.connection s.connection τ) p q) :
    SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) p ≠ SignedQuotient.point _ q := by
  classical
  let joined := Relation.EqvGen
    (fun r s : a.OrientedPoint => ∃ τ, IsTwistedIso φ r.connection s.connection τ)
  let f : (a.OrientedPoint →₀ ℤ) →+ ZMod 2 :=
    Finsupp.liftAddHom fun r => zmultiplesHom (ZMod 2) (if joined p r then 1 else 0)
  have hle : signedRelations (TwistedFloerData.SamePoint (a := a)) ≤ f.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨r, s, ε, ⟨τ, hτ, -⟩, hε, rfl⟩
    have hrs : joined p r ↔ joined p s :=
      ⟨fun hr => .trans _ _ _ hr (.rel _ _ ⟨τ, hτ⟩),
        fun hs => .trans _ _ _ hs (.symm _ _ (.rel _ _ ⟨τ, hτ⟩))⟩
    rcases Int.isUnit_iff.1 hε with rfl | rfl <;>
      simp only [f, SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, Finsupp.liftAddHom_apply_single,
        zmultiplesHom_apply, hrs, one_zsmul, neg_zsmul, sub_self, CharTwo.neg_eq]
  intro e
  have h1 : joined p p := .refl p
  have h2 := AddMonoidHom.mem_ker.1 (hle (QuotientAddGroup.eq.1 e))
  rw [map_add, map_neg] at h2
  simp [f, h1, show ¬ joined p q from h] at h2

/-- The differential counts trajectories of index one by their starts: where none leaves the
connection of an oriented point, that point goes to zero. -/
theorem differential_point_eq_zero {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} (p : a.OrientedPoint)
    (h : ∀ (β : FrameOneForm a.atlas) (B : ℝ → FrameOneForm a.atlas),
      IsFlowLine a.metric a.perturbation p.connection.spin p.connection.form β B →
        ¬ HasIndex a.metric a.perturbation p.connection.spin B 1) :
    a.differential (SignedQuotient.point _ p) = 0 := by
  have hv : countValue (TwistedFloerData.SamePoint (a := a)) TwistedFloerData.IsIncidence p = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun O => dif_neg (by
      rintro ⟨v, ⟨q, σ, ⟨B, -, -, -, hB, hi, -⟩, -, -⟩, -⟩
      exact h _ B hB hi)
  show countHom TwistedFloerData.SamePoint TwistedFloerData.SamePoint TwistedFloerData.IsIncidence _ = 0
  rw [countHom]
  split_ifs with hle
  · rw [SignedQuotient.point, QuotientAddGroup.lift_mk, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, one_zsmul, hv]
  · rfl

/-! ### The quotient by the classes -/

/-- The flat metric of the three-torus. -/
def flatTorusMetric : BifoldMetric TorusTurn.torusAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have h : jacobian ψ r = 1 := by
      ext a b
      rw [jacobian, Matrix.of_apply, TorusTurn.fderiv_lift hl hr]
      simp [Matrix.one_apply]
    simp [h]

/-- On the flat three-torus the dual of a torus identifies two critical connections that no
isomorphism of determinant one joins. -/
theorem exists_critical_identified_torus :
    ∃ c c' : MarkedConnection TorusTurn.torusAtlas univ (∅ : Set TorusModel.Torus),
      c.form ∈ criticalForms flatTorusMetric ([] : Perturbation _ univ ∅) c.spin ∧
        c'.form ∈ criticalForms flatTorusMetric ([] : Perturbation _ univ ∅) c'.spin ∧
        (∃ τ, IsTwistedIso (dualClasses TorusTurn.firstTorus) c c' τ) ∧ ∀ τ, ¬ c.IsIso c' τ :=
  GaugeAnalysis.TwistedTorusClasses.exists_critical_identified flatTorusMetric

section Counts

open TwistedFloerData

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}

/-- One orbit from a point, with one signed end, is counted as the sign times that end. -/
theorem differential_value
    (hrel : ∀ p q ε, SamePoint (a := a) p q ε → IsUnit ε →
      countValue (SamePoint (a := a)) IsIncidence p = ε • countValue _ IsIncidence q)
    {x y : a.OrientedPoint} {O : Set (ℝ → FrameOneForm a.atlas)} {σ : ℤ} (hσ : IsUnit σ)
    (hO : IsIncidence x O y σ)
    (hu : ∀ q σ', IsIncidence x O q σ' → IsUnit σ' →
      σ' • SignedQuotient.point (SamePoint (a := a)) q = σ • SignedQuotient.point _ y)
    (honly : ∀ O' q σ', IsIncidence x O' q σ' → O' = O) :
    a.differential (SignedQuotient.point _ x) = σ • SignedQuotient.point _ y ∧
      ((∀ n : ℤ, n • SignedQuotient.point (SamePoint (a := a)) y = 0 → n = 0) →
        a.differential ≠ 0) := by
  have h1 : a.differential (SignedQuotient.point _ x) = σ • SignedQuotient.point _ y := by
    rw [TwistedFloerData.differential, countHom_point hrel, countValue,
      finsum_eq_single _ O fun O' hO' => dif_neg fun ⟨_, ⟨q, τ, h, _⟩, _⟩ => hO' (honly O' q τ h)]
    have hex : ∃! v, ∃ q σ', IsIncidence x O q σ' ∧ IsUnit σ' ∧
        v = σ' • SignedQuotient.point (SamePoint (a := a)) q :=
      ⟨_, ⟨y, σ, hO, hσ, rfl⟩, fun _ ⟨q, τ, h, hτ, hv⟩ => hv.trans (hu q τ h hτ)⟩
    rw [dif_pos hex]
    obtain ⟨q, τ, h, hτ, hv⟩ := hex.choose_spec.1
    exact hv.trans (hu q τ h hτ)
  exact ⟨h1, fun hy h0 => hσ.ne_zero <| hy σ <| by rw [← h1, h0, AddMonoidHom.zero_apply]⟩

/-- Without trajectories of index one the homology is the group of the classes: it sees every
identification that the group `φ` makes, and nothing else. -/
theorem homology_no_trajectory
    (h : ∀ (p : a.OrientedPoint) (β : FrameOneForm a.atlas) (B : ℝ → FrameOneForm a.atlas),
      IsFlowLine a.metric a.perturbation p.connection.spin p.connection.form β B →
        ¬ HasIndex a.metric a.perturbation p.connection.spin B 1) :
    Nonempty (a.homology ≃+ a.Chain) := by
  have hd : a.differential = 0 := by
    refine AddMonoidHom.ext fun z => ?_
    induction z using QuotientAddGroup.induction_on with
    | _ z => ?_
    induction z using Finsupp.induction_linear with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add u v hu hv => rw [QuotientAddGroup.mk_add, map_add, map_add, hu, hv]
    | single p n =>
      have e : (QuotientAddGroup.mk (Finsupp.single p n) : a.Chain) =
          n • SignedQuotient.point _ p := by
        rw [SignedQuotient.point, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [e, map_zsmul, differential_point_eq_zero p (h p), zsmul_zero, AddMonoidHom.zero_apply]
  have hc : a.differential.ker = ⊤ := by simp [hd]
  have hb : a.differential.range.addSubgroupOf a.differential.ker = ⊥ := by simp [hd]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hb).trans (QuotientAddGroup.quotientBot.trans
    ((AddEquiv.addSubgroupCongr hc).trans AddSubgroup.topEquiv))⟩

end Counts

/-! ### The trivial group -/

section Untwisted

variable {X : TwistedLink}

/-- For the trivial group, the points of the quotient are the critical connections up to the
isomorphisms of determinant one. -/
theorem isTwistedIso_bot_iff (a : TwistedFloerData X ⊥)
    (c c' : MarkedConnection a.atlas univ X.curve) (τ : FrameZeroForm a.atlas) :
    IsTwistedIso ⊥ c c' τ ↔ c.IsIso c' τ := by
  have hK : IsClosed X.link := by
    obtain ⟨n, e, he, -, hK⟩ := X.isSmoothLink
    rw [← hK]
    exact isClosed_iUnion_of_finite fun i =>
      (isCompact_range (he i).isEmbedding.continuous).isClosed
  exact SignClassSanity.isTwistedIso_bot
    (isOpen_univ.sdiff (hK.union X.isLinkLocus.1)) c c' τ

/-- For the trivial group the chains reduce modulo two to those of the marked bifold with the same
atlas, metric and perturbation: an oriented point goes to the class of its connection, whatever
its orientation. -/
theorem exists_reduction_bot (a : TwistedFloerData X ⊥) :
    let b : InstantonWeb.FloerData (𝓡 3) X.link univ X.curve :=
      ⟨a.atlas, a.bifold.isOriented, a.isConvex, a.metric, a.perturbation, a.isGood⟩
    ∃ r : a.Chain →+ b.Chain, ∀ p : a.OrientedPoint,
      r (SignedQuotient.point _ p) = Finsupp.single (Quot.mk _ p.point) 1 ∧
        r (-SignedQuotient.point _ p) = r (SignedQuotient.point _ p) := by
  intro b
  let f : (a.OrientedPoint →₀ ℤ) →+ b.Chain :=
    Finsupp.liftAddHom fun p => zmultiplesHom b.Chain (Finsupp.single (Quot.mk _ p.point) 1)
  have hneg : ∀ x : b.Chain, -x = x := fun x => by
    ext y
    exact CharTwo.neg_eq _
  have hle : signedRelations (TwistedFloerData.SamePoint (a := a)) ≤ f.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨p, q, ε, ⟨τ, hτ, -⟩, hε, rfl⟩
    have e : (Quot.mk _ p.point : b.CriticalClass) = Quot.mk _ q.point :=
      Quot.sound ⟨τ, (isTwistedIso_bot_iff a _ _ τ).1 hτ⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub]
    simp only [f, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, e]
    rcases Int.isUnit_iff.1 hε with rfl | rfl
    · exact sub_self _
    · rw [one_zsmul, neg_zsmul, one_zsmul, hneg]
      exact sub_self _
  refine ⟨QuotientAddGroup.lift _ _ hle, fun p => ⟨?_, by rw [map_neg, hneg]⟩⟩
  rw [SignedQuotient.point, QuotientAddGroup.lift_mk]
  simp [f]
  rfl

end Untwisted

/-! ### A singular line -/

section Line

open SpaceModel Module
open InstantonWeb.BifoldSanity (lineAtlas_isRegularPoint fderiv_square square square_mem_axis)

/-- The chart `(t, z) ↦ (t, z²)` of space with a singular line is positive off the line. -/
theorem isPositive_lineAtlas : IsPositiveAtlas spaceOrientation BifoldSanity.lineAtlas := by
  intro i x hx
  obtain ⟨⟩ := i
  have hne := (lineAtlas_isRegularPoint x).1 hx
  let D : Coord 3 →ₗ[ℝ] Coord 3 := (fderiv ℝ square x).toLinearMap
  have hdet : LinearMap.det D = 4 * (x 1 ^ 2 + x 2 ^ 2) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis D, Matrix.det_fin_three]
    simp [D, LinearMap.toMatrix_apply, fderiv_square]
    ring
  have hpos : 0 < LinearMap.det D := by
    rw [hdet]
    rcases not_and_or.1 hne with h | h <;> positivity
  have hv : (fun k => mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) (BifoldSanity.lineAtlas.chart ()) x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) =
      ⇑D ∘ ⇑spaceFrame := by
    funext k
    rw [mfderiv_eq_fderiv]
    simp [spaceFrame, D]
    rfl
  rw [hv]
  show Manifold.frameSign spaceFrame.orientation (⇑D ∘ ⇑spaceFrame) = 1
  rw [Manifold.frameSign_comp_basis _ _ _ hpos.ne', sign_pos hpos,
    Manifold.frameSign_basis_of_eq rfl]
  simp

/-- The changes of that chart are the identity or the half turn, so preserve orientation. -/
theorem isOriented_lineAtlas : BifoldSanity.lineAtlas.IsOriented := by
  intro i j U ψ hl r hr
  have hl' : BifoldSanity.lineAtlas.IsLift () () U ψ := hl
  obtain ⟨hU, -, -, hψ, -⟩ := id hl'
  have h1 : ∀ q ∈ U ∩ {q : Coord 3 | ¬ (q 1 = 0 ∧ q 2 = 0)}, (jacobian ψ q).det = 1 := by
    rintro q ⟨hq, hqf⟩
    rcases BifoldSanity.lineAtlas_lift_eventually hl' hq hqf with e | e
    · rw [show jacobian ψ q = jacobian id q by ext a b; simp [jacobian, e.fderiv_eq], jacobian_id]
      simp
    · rw [show jacobian ψ q = jacobian (signAct BifoldSanity.turn) q by
        ext a b; simp [jacobian, e.fderiv_eq], BifoldSanity.jacobian_turn]
      simp [Matrix.det_diagonal, Fin.prod_univ_three]
  have hj : ∀ a b, ContinuousOn (fun q => jacobian ψ q a b) U := fun a b =>
    (PiLp.continuous_apply 2 _ a).comp_continuousOn
      ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
  have hc : ContinuousOn (fun q => (jacobian ψ q).det) U := by
    simp only [Matrix.det_fin_three]
    fun_prop
  have e : (jacobian ψ r).det = 1 := Set.EqOn.of_subset_closure (fun q hq => h1 q hq) hc
    continuousOn_const inter_subset_left
    (hU.inter_closure.trans' (by rw [BifoldSanity.dense_offAxis.closure_eq]; simp)) hr
  rw [e]
  exact one_pos

/-- Space with a singular line has a positive orbifold structure. -/
def linePositive : PositiveAtlas spaceOrientation axis :=
  ⟨BifoldSanity.lineAtlas, isPositive_lineAtlas, isOriented_lineAtlas⟩

/-- Its link is the whole line, and on it the chart has a local group of order two. -/
theorem linePositive_axis :
    axis.Nonempty ∧ linePositive.atlas.axes () = {1, 2} ∧
      ∀ x : Coord 3, linePositive.atlas.chart () x ∈ axis ↔ x 1 = 0 ∧ x 2 = 0 :=
  ⟨⟨0, by simp [axis]⟩, rfl, square_mem_axis⟩

/-- For the reversed orientation that chart is not positive. -/
theorem not_exists_reversed_line :
    ¬ ∃ P : PositiveAtlas (-spaceOrientation) axis, P.atlas = BifoldSanity.lineAtlas := by
  rintro ⟨⟨A, hP, _⟩, rfl⟩
  have hx : BifoldSanity.lineAtlas.IsRegularPoint () (pt 0 1 0) :=
    (lineAtlas_isRegularPoint _).2 (by simp)
  have h1 := hP () _ hx
  have h2 := isPositive_lineAtlas () _ hx
  unfold Manifold.frameSign at h1 h2
  split_ifs at h1 with ha
  · obtain ⟨u, hu, ho⟩ := ha
    split_ifs at h2 with hb
    · obtain ⟨u', hu', ho'⟩ := hb
      rw [DFunLike.coe_injective (hu.trans hu'.symm)] at ho
      exact Module.Ray.ne_neg_self _ (ho'.symm.trans ho)
    · exact absurd h2 (by norm_num)
  · exact absurd h1 (by norm_num)

end Line

/-! ### Reversed framings -/

section Signs

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
  {g : BifoldMetric A} (ξ : OrbifoldField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (K ∪ w)))

/-- Zero is a section of the orienting operators. -/
theorem zero_mem_orientingSections (P : BifoldBundle A) :
    (0 : PairPaths A) ∈ orientingSections P := by
  have hi : ∀ (T : Set ℝ) (f : ℝ → ℝ), ∀ (i : A.Index) (C : Set (Coord 3)) (k : ℕ),
      ∃ c : ℝ, ∀ t ∈ T, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => ((0 : PairPaths A) p.1).1 i p.2) (t, x)‖ ≤
            c * f t ∧
          ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => ((0 : PairPaths A) p.1).2 i p.2 μ)
            (t, x)‖ ≤ c * f t :=
    fun T f i C k => ⟨0, fun t _ x _ => ⟨by simp, fun μ => by simp⟩⟩
  refine ⟨fun t => ⟨⟨fun i => contDiffOn_const, fun _ _ _ => rfl, fun i x => ?_, ?_⟩,
    ⟨fun i μ => contDiffOn_const, fun _ _ _ => rfl, fun i x μ => ?_, ?_⟩⟩,
    fun i => ⟨contDiffOn_const, fun _ => contDiffOn_const⟩,
    ⟨1, one_pos, fun i C _ _ k => hi _ _ i C k⟩, fun η _ i C _ _ k => hi _ _ i C k⟩
  · exact (star_zero End3).trans neg_zero.symm
  · intro i j U ψ _ r _ _
    simp
  · exact (star_zero End3).trans neg_zero.symm
  · intro i j U ψ _ r _ _ μ
    simp only [Pi.zero_apply, Prod.snd_zero, smul_zero_end, Finset.sum_const_zero,
      zero_mul, mul_zero]

/-- With an evaluation its negative is one. -/
theorem neg_mem_pointEvaluations {q : PairPaths A → ℝ} (hq : q ∈ pointEvaluations A) :
    (fun u => -q u) ∈ pointEvaluations A := by
  obtain ⟨t, i, x, a, b, hx, rfl⟩ := hq
  refine ⟨t, i, x, -a, -b, hx, funext fun u => ?_⟩
  simp [innerEnd, Finset.sum_neg_distrib, neg_div, add_comm]

/-- The extended Hessian takes zero to zero. -/
theorem extendedHessian_zero (B : FrameOneForm A) :
    extendedHessian g π L B (0 : FramePair A) = 0 := by
  have hp : ∀ μ, pderiv μ (fun _ : Coord 3 => (0 : End3)) = 0 := fun μ => funext fun x => by
    simp [pderiv, fderiv_fun_const]
  refine Prod.ext ?_ ?_
  · funext i x
    have hr : ∀ μ, raised g (0 : FrameOneForm A) i μ = fun _ => 0 := fun μ => funext fun y => by
      simp [raised, smul_zero_end]
    simp [extendedHessian, covAdjoint, hr, hp]
  · funext i x μ
    have hs : ∀ s : ℝ, s • (0 : FrameOneForm A) = 0 := fun s =>
      funext fun _ => funext fun _ => funext fun _ => smul_zero_end s
    simp [extendedHessian, starTwo, covCurl, covDeriv, Perturbation.gradientDeriv, pderiv, hs]

/-- The operator of a critical point takes zero to zero. -/
theorem endOperator_zero (α : FrameOneForm A) : endOperator ξ π L α 0 = 0 := by
  have hI : ξ.pairI (0 : FramePair A) = 0 := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_)
    · simp [OrbifoldField.pairI, smul_zero_end]
    · simp [OrbifoldField.pairI, starTwo, smul_zero_end]
  funext t
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp [endOperator, pathOperator, homotopyHessian, extendedHessian_zero, hI, timeDerivative,
    restrictToCharts, smul_zero_end]

/-- A framing with one equation reversed has the relative sign `-1` to the framing: the two give
the two orientations of the determinant. -/
theorem relSign_negRow_endOperator (α : FrameOneForm A)
    {b : Border (PairPaths A) (PairPaths A)}
    (hb : b.IsFraming (endOperator ξ π L α) (orientingSections P) (orientingSections P)
      (pointEvaluations A)) (k : Fin b.n) :
    (b.negRow k).IsFraming (endOperator ξ π L α) (orientingSections P) (orientingSections P)
        (pointEvaluations A) ∧
      relSign (endOperator ξ π L α) (orientingSections P) (orientingSections P)
        (pointEvaluations A) (b.negRow k) b = -1 :=
  ⟨hb.negRow (fun _ => neg_mem_pointEvaluations) k,
    SingularInstanton.relSign_negRow hb (fun _ => neg_mem_pointEvaluations)
      (zero_mem_orientingSections P) (zero_mem_orientingSections P) (endOperator_zero ξ π L α) k⟩

/-- A framing gets one more unknown and one more equation, which reads it off. -/
theorem exists_isFraming_succ {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {b : Border U T}
    (hb : b.IsFraming D U0 T0 Q0) (h0 : (0 : T) ∈ T0) (hQ : (0 : U → ℝ) ∈ Q0) :
    ∃ b' : Border U T, b'.IsFraming D U0 T0 Q0 ∧ b'.n = b.n + 1 := by
  refine ⟨⟨b.m + 1, b.n + 1, b.padψ (b.m + 1), b.padQ (b.n + 1),
    b.padM (b.m + 1) (b.n + 1)⟩, ?_, rfl⟩
  rw [Border.isFraming_mk_iff]
  refine ⟨fun j => ?_, fun i => ?_, fun u hu v hv => funext fun i => ?_,
    fun c u hu => funext fun i => ?_, fun f hf y => hb.existsUnique_pad 1 hf y⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Border.padψ_castAdd]; exact hb.1 j
    · rw [Border.padψ_natAdd]; exact h0
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Border.padQ_castAdd]; exact hb.2.1 i
    · simp only [Border.padQ_natAdd]; exact hQ
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.padQ_castAdd] using congrFun (hb.2.2.1 u hu v hv) i
    · simp [Border.padQ_natAdd]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.padQ_castAdd] using congrFun (hb.2.2.2.1 c u hu) i
    · simp [Border.padQ_natAdd]

/-- Where the bifold has a point, every operator of a critical point with a framing has two
framings of relative sign `-1`. -/
theorem exists_relSign_eq_neg_one (α : FrameOneForm A) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) {b : Border (PairPaths A) (PairPaths A)}
    (hb : b.IsFraming (endOperator ξ π L α) (orientingSections P) (orientingSections P)
      (pointEvaluations A)) :
    ∃ b₁ b₂ : Border (PairPaths A) (PairPaths A),
      b₁.IsFraming (endOperator ξ π L α) (orientingSections P) (orientingSections P)
          (pointEvaluations A) ∧
        b₂.IsFraming (endOperator ξ π L α) (orientingSections P) (orientingSections P)
          (pointEvaluations A) ∧
        relSign (endOperator ξ π L α) (orientingSections P) (orientingSections P)
          (pointEvaluations A) b₂ b₁ = -1 := by
  have hQ : (0 : PairPaths A → ℝ) ∈ pointEvaluations A :=
    ⟨0, i, x, 0, 0, hx, funext fun u => by simp [innerEnd]⟩
  obtain ⟨b₁, h₁, hn⟩ := exists_isFraming_succ hb (zero_mem_orientingSections P) hQ
  obtain ⟨h₂, hs⟩ := relSign_negRow_endOperator ξ π L α h₁ ⟨0, by omega⟩
  exact ⟨b₁, _, h₁, h₂, hs⟩

end Signs

/-- Reversing one equation of its framing turns an oriented point into minus itself. -/
theorem point_negRow {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} (p : a.OrientedPoint) (k : Fin p.framing.n) :
    ∃ q : a.OrientedPoint, q.point = p.point ∧ q.framing = p.framing.negRow k ∧
      SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) q =
        -SignedQuotient.point _ p := by
  obtain ⟨hf, hs⟩ := relSign_negRow_endOperator a.field a.perturbation p.connection.spin
    p.connection.form p.isFraming k
  refine ⟨⟨p.point, _, hf⟩, rfl, rfl, ?_⟩
  rw [point_eq_of_framings (p := ⟨p.point, _, hf⟩) (q := p) rfl isUnit_one.neg hs.symm,
    neg_one_zsmul]

/-- Reversing one equation of the framing of either end of a trajectory turns that end into minus
itself and changes the sign of the trajectory, so a count without signs is not the differential. -/
theorem isIncidence_negRow {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} {p q : a.OrientedPoint} {O : Set (ℝ → FrameOneForm a.atlas)} {σ : ℤ}
    (h : TwistedFloerData.IsIncidence p O q σ) (i : Fin p.framing.n) (j : Fin q.framing.n) :
    ∃ p' q' : a.OrientedPoint,
      SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) p' = -SignedQuotient.point _ p ∧
        SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) q' = -SignedQuotient.point _ q ∧
          TwistedFloerData.IsIncidence p' O q (-σ) ∧
            TwistedFloerData.IsIncidence p O q' (-σ) := by
  obtain ⟨⟨_, _, _⟩, rfl, rfl, hp⟩ := point_negRow p i
  obtain ⟨⟨_, _, _⟩, rfl, rfl, hq⟩ := point_negRow q j
  obtain ⟨B, hβ, hc, hO, hfl, hI, bB, cB, hb, hC, T₀, hT⟩ := h
  have moved : ∀ (f g : PairPaths a.atlas → PairPaths a.atlas)
      (b : Border (PairPaths a.atlas) (PairPaths a.atlas)) (k : Fin b.n),
      ∃ k', (b.negRow k).transport f g = (b.transport f g).negRow k' := fun f g b k => ⟨k, rfl⟩
  refine ⟨_, _, hp, hq, ⟨B, hβ, hc, hO, hfl, hI, bB, cB, hb, hC, T₀, fun T hge => ?_⟩,
    ⟨B, hβ, hc, hO, hfl, hI, bB, cB, hb, hC, T₀, fun T hge => ?_⟩⟩
  · obtain ⟨k, hk⟩ := moved (translate (-T)) (translate T) p.framing i
    obtain ⟨l, hl⟩ := FarFloer.Taubes.Reversal.exists_append_negRow
      (bB.transport (translate T) (translate (-T)))
      (p.framing.transport (translate (-T)) (translate T)) k
    obtain ⟨-, F, hF⟩ := (hT T hge).1 0 ⟨le_rfl, zero_le_one⟩
    show SingularInstanton.TransportSign _ _ _ _ _ _ (-σ)
    rw [hk, hl]
    exact (hT T hge).negRow_left (fun _ => neg_mem_pointEvaluations)
      (zero_mem_orientingSections _)
      (fun v hv w hw => by rw [← hF] at hv hw ⊢; exact F.sub_mem hv hw) l
  · obtain ⟨k, hk⟩ := moved (translate T) (translate (-T)) q.framing j
    obtain ⟨l, hl⟩ := FarFloer.Taubes.Reversal.exists_append_negRow
      (cB.transport (translate (-T)) (translate T))
      (q.framing.transport (translate T) (translate (-T))) k
    have hs := hT T hge
    obtain ⟨⟨F, hF, hlin⟩, -⟩ := hs.1 1 ⟨zero_le_one, le_rfl⟩
    show SingularInstanton.TransportSign _ _ _ _ _ _ (-σ)
    rw [hk, hl]
    rw [← hF] at hs ⊢
    exact hs.negRow_right hlin (fun _ => neg_mem_pointEvaluations) l

/-- As the enlarged group acts freely, an oriented point is related to itself, and to a framing of
its connection with one equation reversed, by one sign only: the two orientations stay apart. -/
theorem samePoint_self_eq {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} {p q : a.OrientedPoint} {ε : ℤ} (hpq : q.point = p.point)
    (h : TwistedFloerData.SamePoint p q ε) :
    (q.framing = p.framing → ε = 1) ∧
      ∀ k : Fin p.framing.n, q.framing = p.framing.negRow k → ε = -1 := by
  obtain ⟨c, g, hg⟩ := q
  obtain rfl : c = p.point := hpq
  obtain ⟨τ, hτ, hε⟩ := h
  have hone := a.actsFreely _ τ p.point.2 hτ
  have hid : p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r)) =
      p.framing := by
    have hf := p.isFraming
    generalize p.framing = b at hf ⊢
    obtain ⟨m, n, ψ, Q, M⟩ := b
    refine congrArg (Sigma.mk m) (congrArg (Sigma.mk n) (Prod.ext (funext fun j => ?_)
      (Prod.ext (funext fun u => funext fun k => ?_) rfl)))
    · have hj : ψ j ∈ orientingSections p.connection.bundle := hf.1 j
      show conjugateBy τ (ψ j) = ψ j
      refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
        (funext fun i => funext fun x => funext fun μ => ?_) <;>
      by_cases hx : x ∈ a.atlas.domain i
      · simp [conjugateBy, hone i x hx]
      · simp [conjugateBy, (hj.1 t).1.2.1 i x hx]
      · simp [conjugateBy, hone i x hx]
      · simp [conjugateBy, congrFun ((hj.1 t).2.2.1 i x hx) μ]
    · obtain ⟨t, i, x, v, w, hx, hq⟩ :
          (fun u => Q u k) ∈ pointEvaluations a.atlas := hf.2.1 k
      show Q (conjugateBy (fun i r => star (τ i r)) u) k = Q u k
      rw [congrFun hq, congrFun hq]
      simp [conjugateBy, hone i x hx]
  replace hε : ε = relSign
      (endOperator a.field a.perturbation p.connection.spin p.connection.form)
      (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)
      (pointEvaluations a.atlas) p.framing g := by
    rw [← hid]
    exact hε
  refine ⟨fun hgp => ?_, fun k hgk => ?_⟩ <;> subst hε
  · obtain rfl : g = p.framing := hgp
    exact SingularInstanton.relSign_self p.isFraming (zero_mem_orientingSections _)
      (zero_mem_orientingSections _)
      (endOperator_zero a.field a.perturbation p.connection.spin p.connection.form)
  · obtain rfl : g = p.framing.negRow k := hgk
    obtain ⟨-, hs⟩ := relSign_negRow_endOperator a.field a.perturbation p.connection.spin
      p.connection.form hg k
    rwa [Border.negRow_negRow] at hs

/-- Where the manifold has a point every critical point has both orientations: two oriented points
over it are opposite in the chain group. -/
theorem exists_opposite {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} (p : a.OrientedPoint) (y : X.Y) :
    ∃ q r : a.OrientedPoint, q.point = p.point ∧ r.point = p.point ∧
      SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) r =
        -SignedQuotient.point _ q := by
  obtain ⟨i, x, hx, -⟩ := a.atlas.exists_chart y
  obtain ⟨b₁, b₂, h₁, h₂, hs⟩ := exists_relSign_eq_neg_one a.field a.perturbation
    p.connection.spin p.connection.form hx p.isFraming
  refine ⟨⟨p.point, b₁, h₁⟩, ⟨p.point, b₂, h₂⟩, rfl, rfl, ?_⟩
  rw [point_eq_of_framings (p := ⟨p.point, b₂, h₂⟩) (q := ⟨p.point, b₁, h₁⟩) rfl
    isUnit_one.neg hs.symm, neg_one_zsmul]

/-! ### The circle times the sphere -/

section CircleSphere

open SphereCircle (sphereLink sphereAtlas sphereMetric curve)

/-- The charts of the circle times the sphere as a positive orbifold structure. -/
def spherePositive : PositiveAtlas SphereCircle.orientation (∅ : Set SphereCircle.Y) :=
  ⟨sphereAtlas, fun c x _ => SphereCircle.frameSign_chartAt c x,
    SphereCircle.isOriented_sphereAtlas⟩

/-- The field of the circle factor. -/
def circleField : OrbifoldField sphereMetric :=
  ⟨SphereCircle.fieldDir, fun c => (SphereCircle.contDiff_fieldDir c).contDiffOn,
    fun c x _ => SphereCircle.unit_fieldDir c x,
    fun _ _ _ _ hl _ hr => SphereCircle.fderiv_lift_fieldDir hl hr⟩

/-- Data on the circle times the sphere, twisted by the circle over a pole: the product metric,
no perturbation and the field of the circle, for any group of classes. -/
def sphereTwisted (φ : AddSubgroup (signClasses SphereCircle.Y)) :
    TwistedFloerData sphereLink φ where
  bifold := spherePositive
  isConvex _ := convex_univ
  metric := sphereMetric
  invariantPerturbation := ⟨[], fun _ _ _ _ => by simp [Perturbation.eval]⟩
  isGood := GaugeAnalysis.WebSphereCircle.isGoodUpTo_nil 2
  actsFreely c _ h := absurd h (SphereCircle.not_mem_criticalSet c)
  field := circleField

/-- The manifold has a point on the curve and one off it. -/
theorem sphereLink_nontrivial : curve.Nonempty ∧ curveᶜ.Nonempty :=
  ⟨⟨SphereCircle.lower, by simp [SphereCircle.lower, curve, SphereCircle.parts_point]⟩,
    ⟨SphereCircle.upper, fun h => SphereCircle.north_ne_neg
      (by simpa [SphereCircle.upper, curve, SphereCircle.parts_point] using h)⟩⟩

variable (φ : AddSubgroup (signClasses SphereCircle.Y))

/-- It has no critical point, as no flat connection has that marking. -/
theorem isEmpty_criticalPoint_sphere : IsEmpty (sphereTwisted φ).CriticalPoint :=
  ⟨fun c => SphereCircle.not_mem_criticalSet c.1 c.2⟩

/-- So its chain group is zero. -/
theorem subsingleton_chain_sphere : Subsingleton (sphereTwisted φ).Chain := by
  have : IsEmpty (sphereTwisted φ).OrientedPoint :=
    ⟨fun p => (isEmpty_criticalPoint_sphere φ).false p.point⟩
  exact (QuotientAddGroup.mk_surjective (s := signedRelations
    (TwistedFloerData.SamePoint (a := sphereTwisted φ)))).subsingleton

/-- The circle times the sphere, twisted by a circle that meets the sphere once, has the homology
zero, unlike the manifold with no points. -/
theorem homology_sphere :
    Subsingleton (sphereTwisted φ).homology ∧
      ¬ Nonempty ((sphereTwisted φ).homology ≃+ ℤ) := by
  have := subsingleton_chain_sphere φ
  have h : Subsingleton (sphereTwisted φ).homology :=
    (QuotientAddGroup.mk_surjective (s := (sphereTwisted φ).differential.range.addSubgroupOf
      (sphereTwisted φ).differential.ker)).subsingleton
  exact ⟨h, fun ⟨e⟩ => not_subsingleton ℤ e.symm.injective.subsingleton⟩

end CircleSphere

/-! ### Positive atlases at the singular points, and data that are regular in every index -/

section PositiveAndGood

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {K : Set Y}

/-- Positivity off the link already makes the changes of charts preserve orientation along the
link, so asking the latter as well takes nothing away: an atlas is that of a positive orbifold
structure exactly when it is positive. -/
theorem exists_positive_iff (o : Manifold.Orientation I Y) (A : BifoldAtlas 3 I Y K) :
    (∃ P : PositiveAtlas o K, P.atlas = A) ↔ IsPositiveAtlas o A :=
  ⟨fun ⟨P, hP⟩ => hP ▸ P.isPositive,
    fun h => ⟨⟨A, h, GaugeAnalysis.isOriented_of_frameSign h⟩, rfl⟩⟩

/-- A change of charts that reverses orientation at one point, also a singular one, is a change of
charts of no positive orbifold structure, for either orientation. -/
theorem not_exists_reversing_change {A : BifoldAtlas 3 I Y K} {i j : A.Index}
    {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (h : A.IsLift i j U ψ) {x : Coord 3} (hx : x ∈ U)
    (hneg : (jacobian ψ x).det < 0) (o : Manifold.Orientation I Y) :
    ¬ ∃ P : PositiveAtlas o K, P.atlas = A := fun hP =>
  lt_asymm hneg (GaugeAnalysis.isOriented_of_frameSign ((exists_positive_iff o A).1 hP) i j U ψ h x hx)

/-- Every link in a closed oriented manifold has a positive orbifold structure with a metric. -/
theorem exists_positive_of_link (X : TwistedLink) :
    ∃ P : PositiveAtlas X.orientation X.link, Nonempty (BifoldMetric P.atlas) := by
  obtain ⟨f, g, -, -, hcov⟩ :=
    GaugeAnalysis.TwistedLinkAtlas.exists_boxCover X.orientation X.isSmoothLink
  exact ⟨⟨GaugeAnalysis.TwistedLinkAtlas.linkAtlas hcov,
    GaugeAnalysis.TwistedLinkAtlas.frameSign_linkAtlas hcov,
    GaugeAnalysis.isOriented_of_frameSign (GaugeAnalysis.TwistedLinkAtlas.frameSign_linkAtlas hcov)⟩,
    GaugeAnalysis.TwistedLinkAtlas.nonempty_metric_linkAtlas hcov⟩

/-- The charts of the data are balls up to homotopy, so that no bundle is twisted over one. -/
theorem contractibleSpace_domain {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) (i : a.atlas.Index) (h : (a.atlas.domain i).Nonempty) :
    ContractibleSpace (a.atlas.domain i) :=
  (a.isConvex i).contractibleSpace h

/-- **Every singular bundle counts**, whatever the charts of the data: a marked connection with
frames over the charts of another atlas of the same orbifold is isomorphic to one with frames over
the charts of the data. -/
theorem exists_corresponds {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) {B : BifoldAtlas 3 (𝓡 3) X.Y X.link} (h : a.atlas.IsJoined B)
    (h' : B.IsJoined a.atlas) (c : MarkedConnection B univ X.curve) :
    ∃ c' : MarkedConnection a.atlas univ X.curve, c'.Corresponds h h' c :=
  let ⟨d, hd⟩ := MarkedConnection.exists_right_isIso a.isConvex c
  ⟨d.left, d, ⟨_, GaugeAnalysis.BifoldConnection.isIso_refl _⟩, _, hd⟩

/-- The source's data, for which the moduli spaces of every index are regular, are data of the
complex. -/
theorem exists_data_of_regular {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    (P : PositiveAtlas X.orientation X.link) (hP : ∀ i, Convex ℝ (P.atlas.domain i))
    (g : BifoldMetric P.atlas) (π : Perturbation P.atlas univ X.curve)
    (hπ : IsInvariantPerturbation φ π) (hreg : ∀ k, IsGoodUpTo g π k) (hfree : ActsFreely φ g π)
    (ξ : OrbifoldField g) : ∃ a : TwistedFloerData X φ, a.bifold = P ∧ HEq a.perturbation π :=
  ⟨⟨P, hP, g, ⟨π, hπ⟩, hreg 2, hfree, ξ⟩, rfl, HEq.rfl⟩

/-- The perturbation of data is 2-good: non-degenerate critical points, regular trajectories of
index at most two, among them those of index one which the differential counts. -/
theorem regular_index_one {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    (a : TwistedFloerData X φ) (p : a.CriticalPoint) {β : FrameOneForm a.atlas}
    (hβ : β ∈ criticalForms a.metric a.perturbation p.1.spin) {B : ℝ → FrameOneForm a.atlas}
    (hB : IsFlowLine a.metric a.perturbation p.1.spin p.1.form β B)
    (h1 : HasIndex a.metric a.perturbation p.1.spin B 1) :
    IsNondegenerate a.metric a.perturbation p.1.spin p.1.form ∧
      IsRegular a.metric a.perturbation p.1.spin B :=
  have h := Supplements.isGoodOver a.isGood p.1 p.2
  ⟨h.1, h.2 β hβ B hB 1 (by norm_num) h1⟩

/-- An orientation of a critical point is one of two: any two of its framings give equal or
opposite generators, according to their relative sign. -/
theorem point_eq_or_eq_neg {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} (p q : a.OrientedPoint) (h : p.point = q.point)
    (hD : SingularInstanton.IsLinearOn (endOperator a.field a.perturbation q.connection.spin
      q.connection.form) (orientingSections q.connection.bundle)
      (orientingSections q.connection.bundle)) :
    SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) p = SignedQuotient.point _ q ∨
      SignedQuotient.point (TwistedFloerData.SamePoint (a := a)) p =
        -SignedQuotient.point _ q := by
  obtain ⟨c, f, hf⟩ := p
  obtain ⟨c', g, hg⟩ := q
  obtain rfl : c = c' := h
  obtain ⟨⟨E, hE, hlin⟩, F, hF⟩ := hD
  rw [SetLike.coe_injective (hF.trans hE.symm)] at hF
  dsimp only [TwistedFloerData.OrientedPoint.connection] at hf hg hE
  have hu : IsUnit (relSign (endOperator a.field a.perturbation c.1.spin c.1.form)
      (orientingSections c.1.bundle) (orientingSections c.1.bundle) (pointEvaluations a.atlas)
      f g) := by
    rw [← hE] at hf hg ⊢
    exact SingularInstanton.isUnit_relSign hlin hf hg
  have hone : f.transport (conjugateBy fun (_ : a.atlas.Index) _ => (1 : End3))
      (conjugateBy fun _ _ => star (1 : End3)) = f := by
    obtain ⟨m, n, v, Q, M⟩ := f
    have e : ∀ u : PairPaths a.atlas, conjugateBy (fun _ _ => (1 : End3)) u = u := fun u => by
      refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
        (funext fun i => funext fun x => funext fun μ => ?_) <;> simp [conjugateBy, star_one]
    show (⟨m, n, fun j => conjugateBy _ (v j), fun u => Q (conjugateBy _ u), M⟩ : Border _ _) = _
    simp only [star_one, e]
  have key := SignedQuotient.point_eq_zsmul (R := TwistedFloerData.SamePoint (a := a))
    (p := ⟨c, f, hf⟩) (q := ⟨c, g, hg⟩)
    ⟨fun _ _ => 1, ⟨GaugeAnalysis.BifoldConnection.isBundleIso_refl c.1.bundle,
      GaugeAnalysis.BifoldConnection.carries_refl c.1.form, 0, φ.zero_mem,
      fun _ _ _ => ⟨fun _ _ _ _ => rfl,
        fun _ => GaugeAnalysis.BifoldConnection.isCompatible_refl c.1.spin⟩⟩, by
      dsimp only
      rw [hone]⟩ hu
  rcases Int.isUnit_iff.1 hu with e | e <;> rw [key, e] <;> simp

end PositiveAndGood

/-! ### Flat data on the twisted three-torus -/

section FlatTorus

open InstantonFloer.Admissible.TorusModel (Torus atlas metric)
open GaugeAnalysis.TwistedTorus (axisUp dualCircle twistedTorusLink secondClass thirdTorus
  circleConnection flippedConnection)
open FarTopology.Excision.TorusValue (torusData torusDataBot)

/-- The atlas, metric and perturbation of data. -/
def settingOf {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} (a : TwistedFloerData X φ) :
    Σ A : BifoldAtlas 3 (𝓡 3) X.Y X.link, BifoldMetric A × Perturbation A univ X.curve :=
  ⟨a.atlas, a.metric, a.perturbation⟩

/-- **The classes decide which data exist.**  The flat metric without perturbation gives data for
the trivial group and for the dual of the torus across the third circle, and for no group that has
the winding of the second coordinate, as the half turn of the frames then fixes a critical
connection. -/
theorem flat_data_twistedTorus :
    (∃ a : TwistedFloerData twistedTorusLink ⊥, settingOf a = ⟨atlas, metric, []⟩) ∧
    (∃ a : TwistedFloerData twistedTorusLink (dualClasses thirdTorus),
      settingOf a = ⟨atlas, metric, []⟩) ∧
    ∀ φ : AddSubgroup (signClasses Torus), secondClass ∈ φ →
      ∀ a : TwistedFloerData twistedTorusLink φ, settingOf a ≠ ⟨atlas, metric, []⟩ := by
  refine ⟨⟨torusDataBot, rfl⟩, ⟨torusData, rfl⟩, fun φ hφ a e => ?_⟩
  obtain ⟨⟨A, _, _⟩, _, g, ⟨π, _⟩, _, hfree, _⟩ := a
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ eq_of_heq h
  exact actsFreely_class.2 φ hφ hfree

/-- Without perturbation the operator of a connection does not see the lift of the bundle. -/
theorem endOperator_nil_spin {P : BifoldBundle atlas}
    (L L' : SpinLift P (univ \ (∅ ∪ dualCircle)))
    (B : FrameOneForm atlas) :
    endOperator axisUp ([] : Perturbation atlas univ dualCircle) L B =
      endOperator axisUp ([] : Perturbation atlas univ dualCircle) L' B := by
  have h' : ∀ C b,
      Perturbation.gradientDeriv ([] : Perturbation atlas univ dualCircle) metric L C b =
        Perturbation.gradientDeriv ([] : Perturbation atlas univ dualCircle) metric L' C b :=
    fun C b => rfl
  funext u t
  simp only [endOperator, pathOperator, homotopyHessian, extendedHessian, h']

/-- **The dual of a torus identifies two generators.**  In flat data for the dual of the torus
across the third circle, each orientation of the first flat connection is the same element as one
of the flipped connection, which no isomorphism of determinant one joins to it. -/
theorem flatTorus_identifies (p : torusData.OrientedPoint) (hp : p.connection = circleConnection) :
    ∃ q : torusData.OrientedPoint, q.connection = flippedConnection ∧
      @Eq torusData.Chain (SignedQuotient.point _ p) (SignedQuotient.point _ q) ∧
      ∀ τ, ¬ p.connection.IsIso q.connection τ := by
  obtain ⟨⟨c, hc⟩, b, hb⟩ := p
  subst hp
  have hb' : b.IsFraming
      (endOperator axisUp ([] : Perturbation atlas univ dualCircle) flippedConnection.spin 0)
      (orientingSections flippedConnection.bundle) (orientingSections flippedConnection.bundle)
      (pointEvaluations atlas) :=
    (endOperator_nil_spin circleConnection.spin flippedConnection.spin 0) ▸ hb
  refine ⟨⟨⟨flippedConnection, GaugeAnalysis.TwistedTorus.zero_mem_criticalSet _⟩, b, hb'⟩, rfl,
    ?_,
    GaugeAnalysis.TwistedTorus.flippedConnection_not_isIso⟩
  refine (point_eq_of_isTwistedIso GaugeAnalysis.TwistedTorus.isTwistedIso_flipped isUnit_one ?_).trans
    (one_zsmul _)
  have h1 : conjugateBy (fun (_ : atlas.Index) (_ : Coord 3) => (1 : End3)) =
      (id : PairPaths atlas → PairPaths atlas) := by
    funext u t
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;> simp [conjugateBy]
  have h2 : conjugateBy (fun (_ : atlas.Index) (_ : Coord 3) => star (1 : End3)) =
      (id : PairPaths atlas → PairPaths atlas) := by simpa using h1
  have hid : Border.transport (conjugateBy fun (_ : atlas.Index) (_ : Coord 3) => (1 : End3))
      (conjugateBy fun (_ : atlas.Index) (_ : Coord 3) => star (1 : End3))
      (b : Border (PairPaths atlas) (PairPaths atlas)) = b := by
    rw [h1, h2]
    rfl
  show (1 : ℤ) = relSign (endOperator axisUp ([] : Perturbation atlas univ dualCircle)
    flippedConnection.spin 0) _ _ _ (Border.transport _ _ b) b
  erw [hid]
  exact (SingularInstanton.relSign_self hb' (zero_mem_orientingSections _)
    (zero_mem_orientingSections _) (endOperator_zero _ _ _ _)).symm

/-- **For the trivial group the data are those of the marked bifold**: convex charts and a 2-good
perturbation, of any kind, for which only the identity of determinant one fixes a critical
connection. -/
theorem exists_data_bot_iff {X : TwistedLink} (P : PositiveAtlas X.orientation X.link)
    (g : BifoldMetric P.atlas) (π : Perturbation P.atlas univ X.curve) (ξ : OrbifoldField g) :
    (∃ a : TwistedFloerData X ⊥, settingOf a = ⟨P.atlas, g, π⟩) ↔
      (∀ i, Convex ℝ (P.atlas.domain i)) ∧ IsGoodUpTo g π 2 ∧
        ∀ (c : MarkedConnection P.atlas univ X.curve) (τ : FrameZeroForm P.atlas),
          c.form ∈ criticalForms g π c.spin → c.IsIso c τ →
            ∀ i, ∀ x ∈ P.atlas.domain i, τ i x = 1 := by
  constructor
  · rintro ⟨a, e⟩
    obtain ⟨⟨A, hA, hA'⟩, hconv, g', ⟨π', hπ'⟩, hgood, hfree, ξ'⟩ := a
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ eq_of_heq h
    exact ⟨hconv, hgood, fun c τ hc hi =>
      hfree c τ hc ((SignClassSanity.isTwistedIso_bot
        (GaugeAnalysis.MarkedExamples.isOpen_range c.spin) c c τ).2 hi)⟩
  · rintro ⟨hconv, hgood, hirr⟩
    exact ⟨⟨P, hconv, g, ⟨π, isInvariant_bot π⟩, hgood, fun c τ hc hτ =>
      hirr c τ hc ((SignClassSanity.isTwistedIso_bot
        (GaugeAnalysis.MarkedExamples.isOpen_range c.spin) c c τ).1 hτ), ξ⟩, rfl⟩

/-- **The chain group of the twisted three-torus is `ℤ`**, for the dual of the torus across the
third circle, and each framed critical connection is a generator. -/
theorem chain_twistedTorus : ∃ e : torusData.Chain ≃+ ℤ, ∀ p : torusData.OrientedPoint,
    IsUnit (e (SignedQuotient.point _ p)) :=
  TorusValue.exists_chain_equiv

/-- **The twisted three-torus has the homology `ℤ`** for the dual of the torus across the third
circle. -/
theorem homology_twistedTorus : Nonempty (torusData.homology ≃+ ℤ) :=
  TorusValue.homology_equiv_int

/-- **The untwisted homology is two copies of the twisted one** on the three-torus: for the trivial
group the same flat data have the homology `ℤ²`. -/
theorem homology_untwistedTorus : Nonempty (torusDataBot.homology ≃+ ℤ × ℤ) ∧
    Nonempty (torusDataBot.homology ≃+ torusData.homology × torusData.homology) := by
  obtain ⟨e⟩ := TorusValue.homology_equiv_prod
  obtain ⟨e'⟩ := TorusValue.homology_equiv_int
  exact ⟨⟨e⟩, ⟨e.trans (AddEquiv.prodCongr e'.symm e'.symm)⟩⟩

end FlatTorus

/-! ### The motions of the framings -/

/-- Framings are carried as connections are: along `τ` and then `τ'` is along the product
`τ' τ`, in that order, which is the isomorphism that composes the two. -/
theorem conjugateBy_comp {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K} (τ τ' : FrameZeroForm A)
    (u : PairPaths A) :
    conjugateBy τ' (conjugateBy τ u) = conjugateBy (fun i r => τ' i r * τ i r) u := by
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp only [conjugateBy, star_mul, mul_assoc]

/-- A path placed late by `T` is the path read in the time that slides from late to early. -/
theorem translate_slideTime {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K} (u : PairPaths A) (T t : ℝ) :
    translate T u t = u (TwistedFloerData.slideTime T 0 t) ∧
      translate (-T) u t = u (TwistedFloerData.slideTime T 1 t) := by
  constructor <;> simp only [translate, TwistedFloerData.slideTime] <;> ring_nf

/-- **Which framing goes to which end.**  Over a constant connection the glued family is, at the
parameter `1`, the operator of the end point moved late by `T`, and at `0` that of the start
point moved early: a framing of either point moved so frames the family there. -/
theorem glued_operator_ends {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K} {g : BifoldMetric A}
    (ξ : OrbifoldField g) (π : Perturbation A univ w) {P : BifoldBundle A}
    (L : SpinLift P (univ \ (K ∪ w))) (α : FrameOneForm A) (T : ℝ) (u : PairPaths A) :
    pathOperator ξ π L (fun _ => α)
        (fun t => Real.smoothTransition (-TwistedFloerData.slideTime (-T) 1 t))
        (translate T u) = translate T (endOperator ξ π L α u) ∧
      pathOperator ξ π L (fun _ => α)
        (fun t => Real.smoothTransition (-TwistedFloerData.slideTime (-T) 0 t))
        (translate (-T) u) = translate (-T) (endOperator ξ π L α u) := by
  have hd : ∀ (c t : ℝ), timeDerivative (translate c u) t = timeDerivative u (t - c) :=
    fun c t => by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_)
    · exact deriv_comp_sub_const (f := fun s => (u s).1 i x) c t
    · exact deriv_comp_sub_const (f := fun s => (u s).2 i x μ) c t
  constructor <;> funext t <;>
    simp only [pathOperator, endOperator, hd, translate, TwistedFloerData.slideTime] <;> ring_nf

/-! ### The operators of the source -/

section Source

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K}
  {g : BifoldMetric A} (ξ : OrbifoldField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (K ∪ w))) (ho : A.IsOriented) {α β : FrameOneForm A}
  {B : ℝ → FrameOneForm A} (h : IsPathBetween P α β B)

include ho h

/-- **The complex linear operator is the source's** `∂̄_B + ∂̄_B*` up to a complex linear term of
order zero, for every metric, perturbation, field and path of connections. -/
theorem pathOperator_source : ∃ Z : PairPaths A → PairPaths A,
    InstantonFloer.Admissible.IsOrderZero P Z ∧
      (∀ u ∈ orientingSections P, Z (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (Z u t)) ∧
        ∀ u ∈ orientingSections P, pathOperator ξ π L B (fun _ => 1) u =
          fun t => restrictToCharts (Dolbeault.cylinderOperator g ξ.toFun B u t) + Z u t :=
  exists_isOrderZero_pathOperator_eq ξ π L ho h.isConnection h.contDiffOn

/-- **The complex orientations of the two determinant lines agree**: the complex linear operators
between the two carry complex framings of the one, with an operator of the limit `α`, to complex
framings of the other, with an operator of the limit `β`, with the sign one. -/
theorem complexOrientations_source [Nonempty M] (hA : ∀ i, Convex ℝ (A.domain i))
    {b c b' c' : Border (PairPaths A) (PairPaths A)} {σ : ℤ}
    (hb : b.IsComplexFraming (pathOperator ξ π L B fun _ => 1) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hc : c.IsComplexFraming (dolbeaultSwitch ξ π L α) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P) (pointEvaluations A))
    (hb' : b'.IsComplexFraming
      (fun u t => restrictToCharts (Dolbeault.cylinderOperator g ξ.toFun B u t))
      (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t)) (orientingSections P)
      (orientingSections P) (pointEvaluations A))
    (hc' : c'.IsComplexFraming (dolbeaultSwitch ξ π L β) (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (orientingSections P) (orientingSections P)
      (pointEvaluations A)) :
    (∃ T₀ : ℝ, ∀ T ≥ T₀, SingularInstanton.TransportSign
      (fun r => dolbeaultHomotopy ξ π L (fun t => B (TwistedFloerData.slideTime T r t))
        (fun _ => 1) fun t => Real.smoothTransition (-TwistedFloerData.slideTime (-T) r t))
      (orientingSections P) (orientingSections P) (pointEvaluations A)
      ((b.transport (translate T) (translate (-T))).append
        (c.transport (translate (-T)) (translate T)))
      ((b'.transport (translate (-T)) (translate T)).append
        (c'.transport (translate T) (translate (-T)))) σ) ↔ σ = 1 :=
  h.transportSign_iff ξ ho hA hb hc hb' hc'

end Source

/-- **The differential is the source's**: its trajectories have the signs which the operators with
the complex linear end `∂̄ + ∂̄*` give, for framings of the limits that stand for the same
orientations. -/
theorem isIncidence_source {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
    {a : TwistedFloerData X φ} {p q : a.OrientedPoint} {O : Set (ℝ → FrameOneForm a.atlas)} {σ : ℤ}
    {f f' : Border (PairPaths a.atlas) (PairPaths a.atlas)} (hf : TwistedFloerData.Matches f p)
    (hf' : TwistedFloerData.Matches f' q) : TwistedFloerData.IsIncidence p O q σ ↔
      ∃ (B : ℝ → FrameOneForm a.atlas) (hβ : p.connection.bundle.IsConnection q.connection.form),
        q.connection = ⟨p.connection.bundle, q.connection.form, hβ, p.connection.spin,
          p.connection.isMarking⟩ ∧
        O = range (fun c : ℝ => fun t => B (t + c)) ∧
          IsFlowLine a.metric a.perturbation p.connection.spin p.connection.form q.connection.form
            B ∧
          HasIndex a.metric a.perturbation p.connection.spin B 1 ∧
            TwistedFloerData.IsDolbeaultSign p f f' B σ :=
  exists_congr fun _ => exists_congr fun hβ => and_congr_right fun hq => and_congr_right fun _ =>
    and_congr_right fun hB => and_congr_right fun _ =>
      (TwistedFloerData.isDolbeaultSign_iff hβ hq hB hf hf').symm

end FarTopology.Excision.TwistedComplexSanity

end
