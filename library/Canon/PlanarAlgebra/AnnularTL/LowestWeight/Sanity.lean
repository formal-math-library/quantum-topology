import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Canon.PlanarAlgebra.AnnularTL.Representation.Sanity
import Canon.PlanarAlgebra.AnnularTL.Witnesses.BaseForm
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Positive
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Laws
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.InvariantOfRep
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.SecondLevel
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.LoopModule
import Canon.Lemmas.Checks.AnnularTL.Dimension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests of invariants and lowest weight modules

The trivial representation at loop value one has the invariant `(0, 1)`, whose lowest weight
module carries a positive form. An eigenvalue that is no root of unity kills the generator, and a
double loop `2` at loop value `1` forces a vector of negative square. The invariants `(0, 0, ±)`
occur at loop value zero and `(2, -1)` at loop value three.
-/

namespace AnnularTL.LowestWeightSanity

universe u v

open RepresentationSanity Witnesses

/-- The trivial representation on the line has the invariant `(0, 1)` and no invariant of the
other two kinds. -/
theorem hasInvariant_lineRep :
    lineRep.HasInvariant (.loop 1) ∧ (∀ s, ¬ lineRep.HasInvariant (.shading s)) ∧
      ∀ k ω, ¬ lineRep.HasInvariant (.rotation k ω) := by
  refine ⟨⟨(hasLowestWeight_lineRep 0).2 rfl, one_pos, fun s => ?_⟩, fun s h => ?_,
    fun k ω h => ?_⟩
  · rw [Complex.ofReal_one, one_smul]
    rfl
  · have h' := DFunLike.congr_fun (h.2.1 s) (1 : ℂ)
    exact one_ne_zero (α := ℂ) h'
  · exact absurd ((hasLowestWeight_lineRep k).1 h.1) k.pos.ne'

/-- Some representation at loop value one has the invariant `(0, 1)`. -/
theorem exists_hasInvariant_loop : ∃ V : ShadedRep.{0} 1, V.HasInvariant (.loop 1) :=
  ⟨lineRep, hasInvariant_lineRep.1⟩

/-- The double loop scalar must be the one by which the double loop acts. -/
theorem not_hasInvariant_loop_two : ¬ lineRep.HasInvariant (.loop 2) := by
  intro h
  have h' := DFunLike.congr_fun (h.2.2 false) (1 : ℂ)
  have h'' : (1 : ℂ) = ((2 : ℝ) : ℂ) • (1 : ℂ) := h'
  norm_num at h''

/-- No representation has both a positive double loop scalar and a shading invariant. -/
theorem not_hasInvariant_loop_and_shading (V : ShadedRep.{0} 1) (s : Bool)
    (h : V.HasInvariant (.loop 1)) : ¬ V.HasInvariant (.shading s) := by
  rintro ⟨-, h0, hs, -⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.empty s))
  have h1 := DFunLike.congr_fun ((h.2.2 s).symm.trans (h0 s)) v
  simp at h1
  exact hv h1

/-- A representation with both empty boundaries nonzero has neither of the invariants
`(0, 0, ±)`. -/
theorem not_hasInvariant_shading_of_nontrivial :
    ∀ (V : ShadedRep.{0} 0) (s : Bool), Nontrivial (V.space (.empty s)) →
      Nontrivial (V.space (.empty !s)) → ¬ V.HasInvariant (.shading s) :=
  fun _ _ _ h h' => not_subsingleton_iff_nontrivial.2 h h'.2.2.2

/-- **A positive double loop needs both shadings**: it passes through the empty boundary of the
other shading, so neither of the two spaces is zero. -/
theorem nontrivial_of_hasInvariant_loop {δ t : ℝ} {V : ShadedRep.{u} δ}
    (h : V.HasInvariant (.loop t)) (s : Bool) : Nontrivial (V.space (.empty s)) := by
  obtain ⟨⟨⟨x, hx, hn⟩, -⟩, ht, hl⟩ := h
  obtain ⟨s', rfl⟩ : ∃ s', x = .empty s' := by
    cases x with
    | empty s' => exact ⟨s', rfl⟩
    | marked k => exact absurd hx (Nat.mul_pos Nat.two_pos k.pos).ne'
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.empty s'))
  by_contra hs
  rw [not_nontrivial_iff_subsingleton] at hs
  refine smul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') hv
    ((DFunLike.congr_fun (hl s') v).symm.trans ?_)
  have key (w : V.space (.empty s)) : w = 0 := Subsingleton.elim _ _
  cases s <;> cases s'
  · exact absurd (key v) hv
  · rw [← V.map_singleLoop_comp.2]
    exact (congrArg (V.map _) (key _)).trans (map_zero (V.map _))
  · rw [← V.map_singleLoop_comp.1]
    exact (congrArg (V.map _) (key _)).trans (map_zero (V.map _))
  · exact absurd (key v) hv

/-- An invariant passes to unitarily equivalent representations, reducible ones too. -/
theorem hasInvariant_of_unitarilyEquivalent {δ : ℝ} {V : ShadedRep.{u} δ} {W : ShadedRep.{v} δ}
    (h : V.UnitarilyEquivalent W) {inv : Invariant} (hV : V.HasInvariant inv) :
    W.HasInvariant inv :=
  hV.of_unitarilyEquivalent h

/-- A representation has at most one invariant: the lowest weight and the scalar there are
determined. -/
theorem hasInvariant_unique :
    ∀ (δ : ℝ) (V : ShadedRep.{0} δ) (inv inv' : Invariant),
      V.HasInvariant inv → V.HasInvariant inv' → inv = inv' := by
  intro δ V inv inv' h h'
  have weight : ∀ a b : ℕ, V.HasLowestWeight a → V.HasLowestWeight b → a ≤ b := fun a b ha hb => by
    obtain ⟨x, hx, hn⟩ := hb.1
    by_contra hlt
    exact not_subsingleton_iff_nontrivial.2 hn (ha.2 x (by omega))
  have empty : ∀ x : ShadedObj, x.size = 2 * 0 → ∃ s, x = .empty s := by
    rintro (s | k) hx
    · exact ⟨s, rfl⟩
    · exact absurd hx (Nat.mul_pos Nat.two_pos k.pos).ne'
  have loop_shading : ∀ t s, V.HasInvariant (.loop t) → V.HasInvariant (.shading s) → False := by
    rintro t s ⟨-, ht, hl⟩ ⟨-, h0, hn, -⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.empty s))
    have e : (t : ℂ) • v = 0 := DFunLike.congr_fun ((hl s).symm.trans (h0 s)) v
    exact hv ((smul_eq_zero.1 e).resolve_left (by exact_mod_cast ht.ne'))
  rcases inv with ⟨k, ω⟩ | t | s <;> rcases inv' with ⟨k', ω'⟩ | t' | s'
  · obtain rfl : k = k' := PNat.eq (le_antisymm (weight _ _ h.1 h'.1) (weight _ _ h'.1 h.1))
    obtain ⟨x, hx, hn⟩ := h.1.1
    obtain rfl : x = .marked k := by
      rcases x with s | l
      · exact absurd hx.symm (Nat.mul_pos Nat.two_pos k.pos).ne'
      · simp only [ShadedObj.size, ShadedObj.weight] at hx
        rw [PNat.eq (show (l : ℕ) = k by omega)]
    obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked k))
    have hmem := HilbertRep.mem_lowestWeightVectors h.1 v
    have e : ω • v = ω' • v := (h.2 v hmem).symm.trans (h'.2 v hmem)
    rw [smul_left_injective ℂ hv e]
  · exact absurd (weight _ _ h.1 h'.1) (by simp)
  · exact absurd (weight _ _ h.1 h'.1) (by simp)
  · exact absurd (weight _ _ h'.1 h.1) (by simp)
  · obtain ⟨x, hx, hn⟩ := h.1.1
    obtain ⟨s, rfl⟩ := empty x hx
    obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.empty s))
    have e : (t : ℂ) • v = (t' : ℂ) • v := DFunLike.congr_fun ((h.2.2 s).symm.trans (h'.2.2 s)) v
    rw [show t = t' by exact_mod_cast smul_left_injective ℂ hv e]
  · exact (loop_shading _ _ h h').elim
  · exact absurd (weight _ _ h'.1 h.1) (by simp)
  · exact (loop_shading _ _ h' h).elim
  · cases s <;> cases s' <;>
      first
      | rfl
      | exact absurd h'.2.2.2 (not_subsingleton_iff_nontrivial.2 h.2.2.1)

/-- The shaded empty boundary alone may carry the representation: then its invariant is
`(0, 0, -)` and it has no invariant `(0, t)`, although the unshaded double loop acts as every
scalar. -/
theorem exists_hasInvariant_shading_true :
    ∃ V : ShadedRep.{0} 0, V.HasInvariant (.shading true) ∧
      Subsingleton (V.space (.empty false)) ∧ ∀ t, ¬ V.HasInvariant (.loop t) := by
  let S : Bool → Submodule ℂ ℂ := fun s => if s then ⊤ else ⊥
  have hS : ∀ s, IsClosed (S s : Set ℂ) := fun s => by cases s <;> simp [S]
  have hn : Nontrivial ((emptyRep S hS).space (.empty true)) :=
    ⟨⟨1, Submodule.mem_top⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  have hs : Subsingleton ((emptyRep S hS).space (.empty false)) :=
    ⟨fun a b => Subtype.ext
      (((Submodule.mem_bot ℂ).1 a.2).trans ((Submodule.mem_bot ℂ).1 b.2).symm)⟩
  have h0 : ∀ s, (emptyRep S hS).map (ShadedDiagram.doubleLoop s) = 0 := fun s => by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    show emptyCoeff (Diagram.concentric 2) • (show ℂ from v.1) = 0
    simp [emptyCoeff, Diagram.concentric]
  have hi : (emptyRep S hS).HasInvariant (.shading true) :=
    ⟨⟨⟨.empty true, rfl, hn⟩, fun x hx => absurd hx (by omega)⟩, h0, hn, hs⟩
  exact ⟨_, hi, hs, fun t ht => Invariant.noConfusion (hasInvariant_unique 0 _ _ _ ht hi)⟩

/-- There are exactly three kinds of invariants. -/
theorem invariant_cases :
    ∀ inv : Invariant, (∃ k ω, inv = .rotation k ω) ∨ (∃ t, inv = .loop t) ∨
      ∃ s, inv = .shading s := by
  rintro (⟨k, ω⟩ | t | s)
  exacts [Or.inl ⟨k, ω, rfl⟩, Or.inr (Or.inl ⟨t, rfl⟩), Or.inr (Or.inr ⟨s, rfl⟩)]

/-- Which data are invariants. -/
theorem isValid_values :
    (Invariant.rotation 2 (-1)).IsValid ∧ ¬ (Invariant.rotation 3 (-1)).IsValid ∧
      (Invariant.loop (1 / 2)).IsValid ∧ ¬ (Invariant.loop 0).IsValid ∧
      ¬ (Invariant.loop (-1)).IsValid ∧ (Invariant.shading true).IsValid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> simp only [Invariant.IsValid] <;> norm_num

/-- At lowest weight three there are three valid invariants, one for each cube root of unity. -/
theorem three_invariants_at_three :
    ∃ f : Fin 3 → Invariant, Function.Injective f ∧
      ∀ i, (f i).IsValid ∧ (f i).base = .marked 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  refine ⟨fun i => .rotation 3 (ζ ^ (i : ℕ)), fun i j e => ?_, fun i => ⟨?_, rfl⟩⟩
  · exact Fin.ext (h.pow_inj i.isLt j.isLt (Invariant.rotation.inj e).2)
  · show (ζ ^ (i : ℕ)) ^ ((3 : ℕ+) : ℕ) = 1
    rw [← pow_mul, mul_comm, pow_mul, show ((3 : ℕ+) : ℕ) = 3 from rfl, h.pow_eq_one, one_pow]

/-- Relations give equalities of classes. -/
theorem classOf_eq_smul_of_mem (inv : Invariant) {x : ShadedObj} (c : ℂ)
    (D D' : ShadedDiagram inv.base x)
    (h : Finsupp.single D' 1 - c • Finsupp.single D 1 ∈ inv.relations x) :
    inv.classOf D' = c • inv.classOf D := by
  show Submodule.Quotient.mk (Finsupp.single D' 1) = c • Submodule.Quotient.mk (Finsupp.single D 1)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact h

/-- Diagrams among the relations have class zero. -/
theorem classOf_eq_zero_of_mem (inv : Invariant) {x : ShadedObj} (D : ShadedDiagram inv.base x)
    (h : Finsupp.single D 1 ∈ inv.relations x) : inv.classOf D = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 h

/-- Loosely equivalent diagrams have the same class. -/
theorem classOf_eq_of_looselyEquivalent (inv : Invariant) {x : ShadedObj}
    (D D' : ShadedDiagram inv.base x) (h : D.1.LooselyEquivalent D'.1) :
    inv.classOf D' = inv.classOf D := by
  show Submodule.Quotient.mk (Finsupp.single D' 1) = Submodule.Quotient.mk (Finsupp.single D 1)
  rw [Submodule.Quotient.eq]
  rcases inv with ⟨k, ω⟩ | t | s <;>
  · rw [Invariant.relations]
    exact Submodule.subset_span (Or.inl ⟨D, D', h, rfl⟩)

/-- The double loop multiplies a class by `t`. -/
theorem classOf_eq_smul (t : ℝ) {x : ShadedObj} (D D' : ShadedDiagram (Invariant.loop t).base x)
    (h : D'.1 = D.1.comp (ShadedDiagram.doubleLoop false).1) :
    (Invariant.loop t).classOf D' = (t : ℂ) • (Invariant.loop t).classOf D := by
  refine classOf_eq_smul_of_mem _ _ _ _ ?_
  rw [Invariant.relations]
  exact Submodule.subset_span (Or.inr ⟨D, D', h, rfl⟩)

/-- A rotation by two points multiplies a class by `ω`. -/
theorem classOf_rotation (k : ℕ+) (ω : ℂ) {x : ShadedObj}
    (D D' : ShadedDiagram (Invariant.rotation k ω).base x)
    (h : D'.1 = D.1.comp (ShadedDiagram.rho k).1) :
    (Invariant.rotation k ω).classOf D' = ω • (Invariant.rotation k ω).classOf D := by
  refine classOf_eq_smul_of_mem _ _ _ _ ?_
  rw [Invariant.relations]
  exact Submodule.subset_span (Or.inr (Or.inr ⟨D, D', h, rfl⟩))

/-- Diagrams with fewer than `2k` curves between the circles vanish. -/
theorem classOf_fewer_through (k : ℕ+) (ω : ℂ) {x : ShadedObj}
    (D : ShadedDiagram (Invariant.rotation k ω).base x)
    (h : D.1.throughCount < 2 * (k : ℕ)) : (Invariant.rotation k ω).classOf D = 0 := by
  refine classOf_eq_zero_of_mem _ _ ?_
  rw [Invariant.relations]
  exact Submodule.subset_span (Or.inr (Or.inl ⟨D, h, rfl⟩))

/-- In the module of `(0, 0, s)` a diagram with a loop vanishes. -/
theorem classOf_loop (s : Bool) {x : ShadedObj} (D : ShadedDiagram (Invariant.shading s).base x)
    (h : D.1.loops ≠ 0) : (Invariant.shading s).classOf D = 0 := by
  refine classOf_eq_zero_of_mem _ _ ?_
  rw [Invariant.relations]
  exact Submodule.subset_span (Or.inr ⟨D, h, rfl⟩)

/-- The lowest weight module of `(0, 1)` carries a positive form at loop value one. -/
theorem carriesPositiveForm_loop_one : (Invariant.loop 1).CarriesPositiveForm 1 := by
  classical
  have hker : ∀ x, (Invariant.loop 1).relations x ≤
      LinearMap.ker (Finsupp.linearCombination ℂ
        (fun _ : ShadedDiagram (Invariant.loop 1).base x => (1 : ℂ))) := by
    intro x
    rw [Invariant.relations, Submodule.span_le]
    have hlc : ∀ (β : Type) (u w : β) (c : ℂ), Finsupp.linearCombination ℂ (fun _ : β => (1 : ℂ))
        (Finsupp.single u 1 - c • Finsupp.single w 1) = 1 - c := fun β u w c => by
      simp [Finsupp.linearCombination_single]
    rintro v (⟨D, D', -, rfl⟩ | ⟨D, D', -, rfl⟩)
    · refine LinearMap.mem_ker.2 ?_
      have := hlc _ D' D 1
      rwa [one_smul, sub_self] at this
    · exact LinearMap.mem_ker.2 ((hlc _ D' D _).trans (by simp))
  let φ : ∀ x, (Invariant.loop 1).LowestWeightModule x →ₗ[ℂ] ℂ := fun x =>
    ((Invariant.loop 1).relations x).liftQ _ (hker x)
  have hφ : ∀ x D, φ x ((Invariant.loop 1).classOf D) = 1 := fun x D => by
    simp [φ, Invariant.classOf, Finsupp.linearCombination_single]
  refine ⟨fun x => LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w => (starRingEnd ℂ) (φ x v) * φ x w) (fun a b w => by simp [add_mul])
    (fun c a w => by simp [mul_assoc]) (fun a b w => by simp [mul_add])
    (fun c a w => by simp; ring), fun x y T D D' TD T'D' _ _ => ?_, fun x v => ?_, ?_⟩
  · simp [hφ]
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [← Complex.normSq_eq_conj_mul_self]
    exact ⟨Complex.normSq_nonneg _, Complex.ofReal_im _⟩
  · simp [hφ]

/-- An eigenvalue other than one at lowest weight one has no positive normalised form. -/
theorem not_carriesPositiveForm_rotation_one {ω : ℂ} (hω : ω ≠ 1) (δ : ℝ) :
    ¬ (Invariant.rotation 1 ω).CarriesPositiveForm δ := by
  rintro ⟨B, -, -, h1⟩
  set I : ShadedDiagram (.marked 1) (.marked 1) :=
    ⟨Diagram.id _, Diagram.isShaded_id _⟩ with hI
  have h₁ : (Invariant.rotation 1 ω).classOf (ShadedDiagram.rho 1) =
      ω • (Invariant.rotation 1 ω).classOf I :=
    classOf_rotation 1 ω I (ShadedDiagram.rho 1) (Diagram.id_comp _).symm
  have h₂ : (Invariant.rotation 1 ω).classOf (ShadedDiagram.rho 1) =
      (Invariant.rotation 1 ω).classOf I :=
    classOf_eq_of_looselyEquivalent (Invariant.rotation 1 ω) I (ShadedDiagram.rho 1)
      ⟨1, rfl⟩
  have h₃ : (ω - 1) • (Invariant.rotation 1 ω).classOf I = 0 := by
    rw [sub_smul, one_smul, ← h₁, h₂, sub_self]
  have h₄ : (Invariant.rotation 1 ω).classOf
      ⟨Diagram.id (Invariant.rotation 1 ω).base.size, Diagram.isShaded_id _⟩ = 0 :=
    (smul_eq_zero.1 h₃).resolve_left (sub_ne_zero.2 hω)
  rw [h₄] at h1
  simp at h1

/-- The turnback over the interval in front of the point `1`, from `0⁺` to `[1]`. -/
def lowTurnback : ShadedDiagram (.empty false) (.marked 1) :=
  ⟨turnbacks 0 1 0, fun a => (a.2 : Fin 0).elim0, fun _ i j _ hj => by
    rw [gapShade_exposed (.marked 1) j fun u hu => hj u _ rfl hu]
    rfl⟩

/-- The other turnback with one closed curve, from `0⁺` to `[1]`. -/
def highTurnback : ShadedDiagram (.empty false) (.marked 1) :=
  ⟨((turnbacks 1 0 1).shiftInner 1).adjoint, fun a => (a.2 : Fin 0).elim0, fun _ i j _ hj => by
    suffices hj' : j % 2 = 1 by
      simp [ShadedObj.gapShade, Diagram.adjoint, Diagram.shiftInner, turnbacks, hj']
    by_contra hne
    refine hj (j / 2 - 1, (1 : Fin 2)) (j / 2, (0 : Fin 2)) ?_ ?_
    · simp [Diagram.adjoint, Diagram.shiftInner, turnbacks, Boundary.shiftInner, Point.shift,
        Point.pos, flipPoint, ShadedObj.size, ShadedObj.weight]
      constructor <;> omega
    · simp [Point.pos, ShadedObj.size, ShadedObj.weight]
      omega⟩

/-- At loop value one the double loop cannot act as two: `‖a - b‖²` would be `-1` for the two
turnbacks `a` and `b` from `0⁺` to `[1]`. -/
theorem not_carriesPositiveForm_loop_two : ¬ (Invariant.loop 2).CarriesPositiveForm 1 := by
  rintro ⟨B, hB, hpos, h1⟩
  let I : ShadedDiagram (.empty false) (.empty false) := ⟨Diagram.id _, Diagram.isShaded_id _⟩
  let a := lowTurnback
  let b := highTurnback
  let c := (Invariant.loop 2).classOf (x := .marked 1)
  have hd : (Invariant.loop 2).classOf (ShadedDiagram.doubleLoop false) =
      (2 : ℂ) • (Invariant.loop 2).classOf I := by
    simpa using classOf_eq_smul 2 I (ShadedDiagram.doubleLoop false) (Diagram.id_comp _).symm
  have hD : ∀ D D' : Diagram (ShadedObj.empty false).size (ShadedObj.empty false).size,
      D.loops = D'.loops → D = D' := fun D D' h => by
    ext1
    · funext u
      rcases u with u | u <;> exact (u.2 : Fin 0).elim0
    · exact h
  have key : ∀ T U : ShadedDiagram (.empty false) (.marked 1),
      ∀ R : ShadedDiagram (.empty false) (.empty false),
      (T.1.adjoint.comp U.1).loops = R.1.loops →
      B _ (c T) (c U) = B _ ((Invariant.loop 2).classOf I) ((Invariant.loop 2).classOf R) := by
    intro T U R h
    have h' := hB (.empty false) (.marked 1) T I U T R (Diagram.comp_id _).symm
      (hD _ _ h).symm
    simpa using h'
  have haa : B _ (c a) (c a) = 1 := (key a a I (by decide)).trans h1
  have hbb : B _ (c b) (c b) = 2 := by
    rw [key b b (ShadedDiagram.doubleLoop false) (by decide), hd, map_smul]
    rw [show B _ ((Invariant.loop 2).classOf I) ((Invariant.loop 2).classOf I) = 1 from h1]
    simp
  have hab : B _ (c a) (c b) = 2 := by
    rw [key a b (ShadedDiagram.doubleLoop false) (by decide), hd, map_smul]
    rw [show B _ ((Invariant.loop 2).classOf I) ((Invariant.loop 2).classOf I) = 1 from h1]
    simp
  have hba : B _ (c b) (c a) = 2 := by
    rw [key b a (ShadedDiagram.doubleLoop false) (by decide), hd, map_smul]
    rw [show B _ ((Invariant.loop 2).classOf I) ((Invariant.loop 2).classOf I) = 1 from h1]
    simp
  have h := (hpos (.marked 1) (c a - c b)).1
  simp only [map_sub, LinearMap.sub_apply, haa, hab, hba, hbb] at h
  norm_num at h

/-- Positivity does not ask that the double loop act as the square of the loop value: for every
`δ > 2` the module of `(0, 4)` carries a positive form, and `4 < δ ^ 2`. -/
theorem carriesPositiveForm_loop_four {δ : ℝ} (hδ : 2 < δ) :
    (Invariant.loop 4).CarriesPositiveForm δ ∧ 4 < δ ^ 2 :=
  ⟨Oriented.carriesPositiveForm_loop_four hδ, by nlinarith⟩

/-- At a negative loop value the module of `(0, 0, +)` carries no positive form: a turnback would
have the square `δ`. -/
theorem not_carriesPositiveForm_shading_of_neg {δ : ℝ} (hδ : δ < 0) :
    ¬ (Invariant.shading false).CarriesPositiveForm δ := by
  rintro ⟨B, hB, hpos, h1⟩
  let I : ShadedDiagram (.empty false) (.empty false) := ⟨Diagram.id _, Diagram.isShaded_id _⟩
  have hI : lowTurnback.1.adjoint.comp lowTurnback.1 = I.1 := by
    ext1
    · funext u
      rcases u with u | u <;> exact (u.2 : Fin 0).elim0
    · decide
  have h := hB (.empty false) (.marked 1) lowTurnback I lowTurnback lowTurnback I
    (Diagram.comp_id _).symm hI.symm
  have h₀ : lowTurnback.1.circles I.1 = 0 := Diagram.circles_id_right _
  have h₁ : lowTurnback.1.adjoint.circles lowTurnback.1 = 1 := by decide
  erw [h₀, h₁] at h
  erw [h1] at h
  rw [pow_zero, one_mul, pow_one, mul_one] at h
  have h' := (hpos (.marked 1) ((Invariant.shading false).classOf lowTurnback)).1
  erw [h] at h'
  simp at h'
  linarith

/-- Some diagram from `[1]` to `0⁺` vanishes in the module of `(1, 1)`. -/
theorem exists_classOf_eq_zero :
    ∃ D : ShadedDiagram (Invariant.rotation 1 1).base (.empty false),
      (Invariant.rotation 1 1).classOf D = 0 := by
  obtain ⟨D⟩ := exists_shadedDiagram (Invariant.rotation 1 1).base (.empty false)
  refine ⟨D, classOf_fewer_through 1 1 D ?_⟩
  have : D.1.throughCount = 0 := by
    rw [Diagram.throughCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rcases he : D.1.arc (Sum.inl (0, i)) with u | u
    · rw [he] at h
      exact absurd h nofun
    · exact (u.2 : Fin 0).elim0
  rw [this]
  norm_num

/-- The form with the value one on all pairs of diagrams is invariant at loop value one, and not
at loop value two, where a cup closed by its cap counts twice. -/
theorem isInvariantForm_of_const
    (B : ∀ x, (Invariant.loop 1).LowestWeightModule x →ₗ⋆[ℂ]
      (Invariant.loop 1).LowestWeightModule x →ₗ[ℂ] ℂ)
    (hB : ∀ x D D', B x ((Invariant.loop 1).classOf D) ((Invariant.loop 1).classOf D') = 1) :
    (Invariant.loop 1).IsInvariantForm 1 B ∧ ¬ (Invariant.loop 1).IsInvariantForm 2 B := by
  refine ⟨fun x y T D D' TD T'D' _ _ => by simp [hB], fun h => ?_⟩
  let I : ShadedDiagram (.empty false) (.empty false) := ⟨Diagram.id _, Diagram.isShaded_id _⟩
  have hc : (turnbacks 0 1 0).adjoint.comp (turnbacks 0 1 0) = Diagram.id 0 := by
    ext1
    · funext u
      rcases u with u | u <;> exact (u.2 : Fin 0).elim0
    · decide
  have h' := h (.empty false) (.marked 1) lowTurnback I lowTurnback lowTurnback I
    (Diagram.comp_id _).symm hc.symm
  erw [hB (.marked 1) lowTurnback lowTurnback, hB (.empty false) I I, mul_one, mul_one] at h'
  have h₀ : (lowTurnback.1.circles (Diagram.id _)) = 0 := Diagram.circles_id_right _
  have h₁ : lowTurnback.1.adjoint.circles lowTurnback.1 = 1 := by decide
  erw [h₀, h₁] at h'
  norm_num at h'

/-- The invariants with positive lowest weight occur: at loop value three there is a representation
with the invariant `(2, -1)`, which does not have the invariant `(2, 1)`. -/
theorem exists_hasInvariant_rotation :
    ∃ V : ShadedRep.{0} ((3 : ℕ) : ℝ), V.HasInvariant (.rotation 2 (-1)) ∧
      ¬ V.HasInvariant (.rotation 2 1) := by
  refine ⟨signTwoRep, ⟨hasLowestWeight_signTwoRep, fun v _ => map_rho_signTwoRep v⟩, fun h => ?_⟩
  let v : signTwoRep.space (.marked 2) := ⟨signVector, signVector_mem⟩
  have h' := h.2 v (HilbertRep.mem_lowestWeightVectors h.1 v)
  rw [map_rho_signTwoRep] at h'
  have h2 : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    nth_rw 1 [← one_smul ℂ v]
    rw [← h', neg_one_smul, neg_add_cancel]
  exact signVector_ne_zero
    (congrArg Subtype.val ((smul_eq_zero.1 h2).resolve_left two_ne_zero))

/-- Lowest weight two excludes both kinds of invariants of lowest weight zero: `(2, -1)` occurs
without any `(0, t)` or `(0, 0, ±)`. -/
theorem exists_hasInvariant_rotation_only :
    ∃ V : ShadedRep.{0} ((3 : ℕ) : ℝ), V.HasInvariant (.rotation 2 (-1)) ∧
      (∀ t, ¬ V.HasInvariant (.loop t)) ∧ ∀ s, ¬ V.HasInvariant (.shading s) := by
  have key : ¬ signTwoRep.HasLowestWeight 0 := by
    rintro ⟨⟨z, hz, hn⟩, -⟩
    exact not_subsingleton_iff_nontrivial.2 hn
      (hasLowestWeight_signTwoRep.2 z (by rw [hz]; norm_num))
  exact ⟨signTwoRep, ⟨hasLowestWeight_signTwoRep, fun v _ => map_rho_signTwoRep v⟩,
    fun t h => key h.1, fun s h => key h.1⟩

/-- The invariant records the eigenvalue of the rotation by two points itself, not its inverse:
at loop value three there is a representation with the invariant `(3, ω)` for a cube root of
unity `ω ≠ 1`, with a nonzero vector that the rotation multiplies by that `ω`. -/
theorem exists_hasInvariant_rotation_cube :
    ∃ (ω : ℂ) (V : ShadedRep.{0} ((3 : ℕ) : ℝ)) (v : V.space (.marked 3)),
      ω ^ 3 = 1 ∧ ω ≠ 1 ∧ V.HasInvariant (.rotation 3 ω) ∧ v ≠ 0 ∧
        V.map (ShadedDiagram.rho 3) v = ω • v := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  exact ⟨_, eigenRep spinThree 3 _, ⟨cubicVector _, cubicVector_mem h.pow_eq_one⟩, h.pow_eq_one,
    h.ne_one (by norm_num),
    ⟨hasLowestWeight_eigenRep (cubicVector_mem h.pow_eq_one) (cubicVector_ne_zero _),
      fun v _ => map_rho_eigenRep v⟩,
    fun e => cubicVector_ne_zero _ (congrArg Subtype.val e), map_rho_eigenRep _⟩

/-- The invariant `(0, t)` needs a positive `t`: zero double loops are the invariants
`(0, 0, ±)`. -/
theorem not_hasInvariant_loop_zero {δ : ℝ} (V : ShadedRep.{0} δ) :
    ¬ V.HasInvariant (.loop 0) :=
  fun h => lt_irrefl 0 h.2.1

/-- The eigenvalue at weight `4` can be `i`, at weight `2` it cannot. -/
theorem isValid_four :
    (Invariant.rotation 4 Complex.I).IsValid ∧ ¬ (Invariant.rotation 2 Complex.I).IsValid := by
  constructor <;> simp [Invariant.IsValid, Complex.I_sq]
  norm_num

/-- The invariants `(0, 0, ±)` occur: at loop value zero there is an irreducible representation
with the invariant `(0, 0, +)` and not `(0, 0, -)`, and the lowest weight module of that invariant
carries a positive form. -/
theorem exists_hasInvariant_shading :
    (∃ V : ShadedRep.{0} 0, V.IsIrreducible ∧ Nontrivial (V.space (.empty false)) ∧
        Subsingleton (V.space (.empty true)) ∧ V.HasInvariant (.shading false) ∧
        ¬ V.HasInvariant (.shading true)) ∧
      (Invariant.shading false).CarriesPositiveForm 0 := by
  obtain ⟨V, hV, hn, hs, hd⟩ := exists_irreducible_zero
  have hi : V.HasInvariant (.shading false) :=
    ⟨⟨⟨.empty false, rfl, hn⟩, fun x hx => absurd hx (by omega)⟩, hd, hn, hs⟩
  exact ⟨⟨V, hV, hn, hs, hi, fun h => not_subsingleton_iff_nontrivial.2 h.2.2.1 hs⟩,
    HilbertRep.carriesPositiveForm (fun E D => E.2.comp D.2) (fun D => D.2.adjoint) hV hi⟩

/-- A unit vector that the rotation multiplies by `ω`, with nothing below it, gives a positive
form on the lowest weight module. -/
theorem carriesPositiveForm_rotation_of_vector {δ : ℝ} (V : ShadedRep.{0} δ) {k : ℕ+} {ω : ℂ}
    (ξ : V.space (.marked k)) (hξ : ‖ξ‖ = 1)
    (hlow : ∀ z : ShadedObj, z.size < 2 * (k : ℕ) → Subsingleton (V.space z))
    (hω : V.map (ShadedDiagram.rho k) ξ = ω • ξ) :
    (Invariant.rotation k ω).CarriesPositiveForm δ :=
  Witnesses.carriesPositiveForm_of_vector V ξ hξ hlow hω

/-- A lowest weight module of positive weight carries a positive form: that of `(2, -1)` at loop
value three. -/
theorem carriesPositiveForm_rotation_two :
    (Invariant.rotation 2 (-1)).CarriesPositiveForm ((3 : ℕ) : ℝ) :=
  Witnesses.carriesPositiveForm_two_neg_one

/-- In the spin representation with three colours the double loop acts as the square of the loop
value, so its invariant is `(0, 9)`. -/
theorem exists_hasInvariant_loop_nine :
    ∃ V : ShadedRep.{0} ((3 : ℕ) : ℝ), V.HasInvariant (.loop 9) ∧
      ∀ s, ∃ v : V.space (.empty s), v ≠ 0 ∧
        V.map (ShadedDiagram.doubleLoop s) v = (9 : ℂ) • v := by
  classical
  let V := spinRep ShadedObj.size (fun x y D => D.IsShaded x y) 3
  have hmap : ∀ s (v : V.space (.empty s)),
      V.map (ShadedDiagram.doubleLoop s) v = (9 : ℂ) • v := by
    intro s v
    suffices ∀ w : EuclideanSpace ℂ (Fin 0 → Fin 3),
        Matrix.toEuclideanLin (spinMatrix 3 (Diagram.concentric 2)) w = (9 : ℂ) • w from this v
    intro w
    let M : Matrix (Fin 0 → Fin 3) (Fin 0 → Fin 3) ℂ := spinMatrix 3 (Diagram.concentric 2)
    have hM : M = (9 : ℂ) • 1 := by
      ext g f
      have h : Keeps (Winding.wind (Diagram.concentric 2)) (Sum.elim f g) := by
        rintro (x | x) <;> exact x.elim0
      obtain rfl : g = f := Subsingleton.elim g f
      refine (if_pos h).trans ?_
      norm_num [Diagram.concentric, Matrix.smul_apply]
    show Matrix.toEuclideanLin M w = (9 : ℂ) • w
    rw [hM, map_smul, LinearMap.smul_apply]
    exact congrArg ((9 : ℂ) • ·) (by simp)
  have hne : ∀ s, ∃ v : V.space (.empty s), v ≠ 0 := fun s => by
    let w : EuclideanSpace ℂ (Fin 0 → Fin 3) := EuclideanSpace.single (fun _ => 0) (1 : ℂ)
    have hw : w ≠ 0 := by simp [w]
    exact ⟨w, hw⟩
  refine ⟨V, ⟨⟨⟨.empty false, rfl, ?_⟩, fun x hx => absurd hx (by omega)⟩, by norm_num,
    fun s => ContinuousLinearMap.ext fun v => ?_⟩, fun s => ?_⟩
  · obtain ⟨v, hv⟩ := hne false
    exact ⟨⟨v, 0, hv⟩⟩
  · rw [hmap]
    simp
  · obtain ⟨v, hv⟩ := hne s
    exact ⟨v, hv, hmap s v⟩

/-- At `0⁺` the module of `(0, t)` is not zero: a diagram with `2d` closed curves is `t ^ d`
times the radial one, and a linear form takes that value. -/
theorem exists_functional_loop :
    ∀ t : ℝ, ∃ φ : (Invariant.loop t).LowestWeightModule (.empty false) →ₗ[ℂ] ℂ,
      ∀ D, φ ((Invariant.loop t).classOf D) = (t : ℂ) ^ (D.1.loops / 2) := by
  intro t
  let F := Finsupp.linearCombination ℂ
    fun D : ShadedDiagram (Invariant.loop t).base (.empty false) => (t : ℂ) ^ (D.1.loops / 2)
  have hle : (Invariant.loop t).relations (.empty false) ≤ LinearMap.ker F := by
    refine Submodule.span_le.2 ?_
    have key : ∀ (D D' : ShadedDiagram (Invariant.loop t).base (.empty false)) (j : ℕ),
        D'.1.loops = 2 * j + D.1.loops →
          F (Finsupp.single D' 1 - (t : ℂ) ^ j • Finsupp.single D 1) = 0 := by
      intro D D' j e
      rw [map_sub, map_smul]
      simp only [F, Finsupp.linearCombination_single, smul_eq_mul, e]
      rw [Nat.mul_add_div (by norm_num : 2 > 0), pow_add]
      ring
    rintro v (⟨D, D', ⟨c, hc⟩, rfl⟩ | ⟨D, D', h, rfl⟩)
    · have := key D D' 0 (by rw [← hc]; simp [Diagram.twist, Diagram.shiftInner])
      rw [pow_zero, one_smul] at this
      exact LinearMap.mem_ker.2 this
    · have := key D D' 1 (by rw [h]; exact (Diagram.comp_concentric D.1 2).2.1)
      rw [pow_one] at this
      exact LinearMap.mem_ker.2 this
  refine ⟨((Invariant.loop t).relations _).liftQ F hle, fun D => ?_⟩
  exact (Submodule.liftQ_apply _ _ _).trans (by simp [F, Finsupp.linearCombination_single])

/-- The two turnbacks from `0⁺` to `[1]` are independent in the module of `(0, 1)`, although at
loop value one the invariant form does not tell them apart: the module is not divided by the
null vectors of the form. -/
theorem classOf_turnbacks_linearIndependent :
    LinearIndependent ℂ ![(Invariant.loop 1).classOf lowTurnback,
      (Invariant.loop 1).classOf highTurnback] := by
  let low : ShadedDiagram (Invariant.loop 1).base (.marked 1) → Bool := fun D =>
    match D.1.arc (Sum.inr (0, (0 : Fin 2))) with
    | Sum.inl _ => false
    | Sum.inr u => u.1 == 0 && u.2.val == 1
  let F := Finsupp.linearCombination ℂ fun D =>
    ((if low D then 1 else 0, if low D then 0 else 1) : ℂ × ℂ)
  have hle : (Invariant.loop 1).relations (.marked 1) ≤ LinearMap.ker F := by
    refine Submodule.span_le.2 ?_
    have key : ∀ (c : ℂ) (D D' : ShadedDiagram (Invariant.loop 1).base (.marked 1)), c = 1 →
        low D' = low D → F (Finsupp.single D' 1 - c • Finsupp.single D 1) = 0 := by
      rintro c D D' rfl e
      rw [map_sub, map_smul, one_smul, sub_eq_zero]
      simp only [F, Finsupp.linearCombination_single, e]
    rintro v (⟨D, D', ⟨c, hc⟩, rfl⟩ | ⟨D, D', h, rfl⟩)
    · have := key 1 D D' rfl (by
        have hb : ∀ u : Boundary 0 2,
            Boundary.shiftInner (-(c * (0 : ℕ))) u = u := by
          rintro (a | a)
          exacts [a.2.elim0, rfl]
        simp only [low, ← hc]
        rw [show (D.1.twist c).arc (Sum.inr (0, (0 : Fin 2))) =
          D.1.arc (Sum.inr (0, (0 : Fin 2))) from hb _])
      rw [one_smul] at this
      exact LinearMap.mem_ker.2 this
    · exact LinearMap.mem_ker.2 <| key _ D D' Complex.ofReal_one (by
        simp only [low]
        rw [h, show (D.1.comp (ShadedDiagram.doubleLoop false).1).arc = D.1.arc from
          (Diagram.comp_concentric D.1 2).1])
  let φ := ((Invariant.loop 1).relations _).liftQ F hle
  have hlow : φ ((Invariant.loop 1).classOf lowTurnback) = ((1, 0) : ℂ × ℂ) := by
    have e : low lowTurnback = true := by decide
    refine (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single ℂ _ _).trans ?_)
    simp [e]
  have hhigh : φ ((Invariant.loop 1).classOf highTurnback) = ((0, 1) : ℂ × ℂ) := by
    have e : low highTurnback = false := by decide
    refine (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single ℂ _ _).trans ?_)
    simp [e]
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have h' := congrArg φ h
  rw [map_add, map_smul, map_smul, hlow, hhigh, map_zero] at h'
  simpa [Prod.ext_iff] using h'

/-- The generator of a lowest weight module with a normalised form is not zero, as for
`(2, -1)`. -/
theorem classOf_radial_ne_zero :
    (Invariant.rotation 2 (-1)).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩ ≠ 0 := by
  obtain ⟨B, -, -, h⟩ := carriesPositiveForm_rotation_two
  intro e
  rw [e] at h
  simp at h

/-- A normalised invariant form gives the turnback over one interval the square `δ`, one circle
being erased, and pairs it with the other turnback to `t`, two curves around the hole being
formed. -/
theorem invariantForm_values {δ t : ℝ}
    (B : ∀ x, (Invariant.loop t).LowestWeightModule x →ₗ⋆[ℂ]
      (Invariant.loop t).LowestWeightModule x →ₗ[ℂ] ℂ)
    (hB : (Invariant.loop t).IsInvariantForm δ B)
    (h1 : B (.empty false) ((Invariant.loop t).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩)
      ((Invariant.loop t).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩) = 1) :
    B (.marked 1) ((Invariant.loop t).classOf lowTurnback)
        ((Invariant.loop t).classOf lowTurnback) = δ ∧
      B (.marked 1) ((Invariant.loop t).classOf lowTurnback)
        ((Invariant.loop t).classOf highTurnback) = t := by
  let I : ShadedDiagram (Invariant.loop t).base (.empty false) :=
    ⟨Diagram.id _, Diagram.isShaded_id _⟩
  let L : ShadedDiagram (Invariant.loop t).base (.empty false) := ShadedDiagram.doubleLoop false
  have hd : (Invariant.loop t).classOf L = (t : ℂ) • (Invariant.loop t).classOf I :=
    classOf_eq_smul t I L (Diagram.id_comp _).symm
  have hD : ∀ D D' : Diagram 0 0, D.loops = D'.loops → D = D' := fun D D' h => by
    ext1
    · funext u
      rcases u with u | u <;> exact (u.2 : Fin 0).elim0
    · exact h
  constructor
  · have h := hB (.empty false) (.marked 1) lowTurnback I lowTurnback lowTurnback I
      (Diagram.comp_id _).symm
      (hD (Diagram.id 0) (lowTurnback.1.adjoint.comp lowTurnback.1) (by decide))
    have h₁ : lowTurnback.1.adjoint.circles lowTurnback.1 = 1 := by decide
    have h₀ : lowTurnback.1.circles I.1 = 0 := Diagram.circles_id_right _
    erw [h₀, h₁] at h
    rw [pow_zero, one_mul, pow_one] at h
    refine h.trans ?_
    erw [h1, mul_one]
  · have h := hB (.empty false) (.marked 1) lowTurnback I highTurnback lowTurnback L
      (Diagram.comp_id _).symm
      (hD (Diagram.concentric 2) (lowTurnback.1.adjoint.comp highTurnback.1) (by decide))
    have h₁ : lowTurnback.1.adjoint.circles highTurnback.1 = 0 := by decide
    have h₀ : lowTurnback.1.circles I.1 = 0 := Diagram.circles_id_right _
    erw [h₀] at h
    try erw [h₁] at h
    rw [pow_zero, one_mul, one_mul, hd, map_smul, smul_eq_mul] at h
    refine h.trans ?_
    erw [h1, mul_one]

/-- The lowest weight module of `(0, 9)` carries a positive form at loop value three, taken from
the spin representation with three colours. -/
theorem carriesPositiveForm_loop_nine :
    (Invariant.loop 9).CarriesPositiveForm ((3 : ℕ) : ℝ) := by
  classical
  obtain ⟨V, hi, hv⟩ := exists_hasInvariant_loop_nine
  obtain ⟨v, hv0, -⟩ := hv false
  let ξ : V.space (.empty false) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hξ : ‖ξ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  let Φ : ∀ x, (ShadedDiagram (.empty false) x →₀ ℂ) →ₗ[ℂ] V.space x :=
    fun x => Finsupp.linearCombination ℂ fun D => V.map D ξ
  have hker : ∀ x, (Invariant.loop 9).relations x ≤ LinearMap.ker (Φ x) := by
    intro x
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · exact HilbertRep.linearCombination_sub_eq_zero
        (congrArg (fun T : V.space _ →L[ℂ] V.space x => T ξ)
          (V.map_eq_of_looselyEquivalent D D' h).symm)
    · refine HilbertRep.linearCombination_sub_smul_single (b := .empty false) (ξ := ξ) ?_
      rw [← V.map_comp_map h.symm (Diagram.comp_concentric D.1 2).2.2,
        ContinuousLinearMap.comp_apply, hi.2.2 false, smul_apply, map_smul]
      rfl
  let Ψ : ∀ x, (Invariant.loop 9).LowestWeightModule x →ₗ[ℂ] V.space x :=
    fun x => ((Invariant.loop 9).relations x).liftQ (Φ x) (hker x)
  have hΨ : ∀ {x} (D : ShadedDiagram (Invariant.loop 9).base x),
      Ψ x ((Invariant.loop 9).classOf D) = V.map D ξ := fun {x} D =>
    (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _))
  refine ⟨fun x => ((innerₛₗ ℂ).comp (Ψ x)).compl₂ (Ψ x), ?_, fun x v => ?_, ?_⟩
  · intro x y T D D' TD T'D' hTD hT'D'
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, hΨ]
    have h₁ : V.map T (V.map D ξ) = (((3 : ℕ) : ℝ) : ℂ) ^ T.1.circles D.1 • V.map TD ξ := by
      rw [show TD = ⟨T.1.comp D.1, T.2.comp D.2⟩ from Subtype.ext hTD]
      exact DFunLike.congr_fun (V.map_comp T D (T.2.comp D.2)) ξ
    have h₂ : V.map (⟨T.1.adjoint, T.2.adjoint⟩ : ShadedDiagram y x) (V.map D' ξ) =
        (((3 : ℕ) : ℝ) : ℂ) ^ T.1.adjoint.circles D'.1 • V.map T'D' ξ := by
      rw [show T'D' = ⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ from Subtype.ext hT'D']
      exact DFunLike.congr_fun
        (V.map_comp ⟨T.1.adjoint, T.2.adjoint⟩ D' (T.2.adjoint.comp D'.2)) ξ
    have h := V.inner_map T T.2.adjoint (V.map D ξ) (V.map D' ξ)
    rw [h₁, h₂, inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal] at h
    exact h
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, hΨ]
    show inner ℂ (V.map ⟨Diagram.id _, Diagram.isShaded_id _⟩ ξ)
      (V.map ⟨Diagram.id _, Diagram.isShaded_id _⟩ ξ) = (1 : ℂ)
    rw [V.map_id]
    simp [inner_self_eq_norm_sq_to_K, hξ]

/-- Validity together with positivity gives the range of the parameter: a valid `(0, t)` whose
module carries a positive normalised form at loop value `δ` has `δ > 0` and `t ≤ δ ^ 2`, that is
`0 < μ ≤ δ` for `t = μ ^ 2`, by the Gram matrix of the two turnbacks. -/
theorem le_sq_of_isValid_of_carriesPositiveForm {δ t : ℝ} (ht : (Invariant.loop t).IsValid)
    (h : (Invariant.loop t).CarriesPositiveForm δ) : 0 < δ ∧ t ≤ δ ^ 2 := by
  obtain ⟨B, hB, hpos, h1⟩ := h
  let I : ShadedDiagram (Invariant.loop t).base (.empty false) :=
    ⟨Diagram.id _, Diagram.isShaded_id _⟩
  let L : ShadedDiagram (Invariant.loop t).base (.empty false) := ShadedDiagram.doubleLoop false
  let c := (Invariant.loop t).classOf (x := .marked 1)
  have hd : (Invariant.loop t).classOf L = (t : ℂ) • (Invariant.loop t).classOf I :=
    classOf_eq_smul t I L (Diagram.id_comp _).symm
  have hD : ∀ D D' : Diagram 0 0, D.loops = D'.loops → D = D' := fun D D' h => by
    ext1
    · funext u
      rcases u with u | u <;> exact (u.2 : Fin 0).elim0
    · exact h
  obtain ⟨haa, hab⟩ := invariantForm_values B hB h1
  have key : ∀ T U : ShadedDiagram (.empty false) (.marked 1), ∀ n : ℕ,
      (T.1.adjoint.comp U.1).loops = 2 → T.1.adjoint.circles U.1 = n →
      B _ (c T) (c U) = (δ : ℂ) ^ n * t := by
    intro T U n hl hn
    have h := hB (.empty false) (.marked 1) T I U T L (Diagram.comp_id _).symm
      (hD (Diagram.concentric 2) (T.1.adjoint.comp U.1) hl.symm)
    have h₀ : T.1.circles I.1 = 0 := Diagram.circles_id_right _
    erw [h₀, hn] at h
    rw [pow_zero, one_mul, hd, map_smul, smul_eq_mul] at h
    refine h.trans ?_
    erw [h1, mul_one]
  have hbb : B _ (c highTurnback) (c highTurnback) = (δ : ℂ) * t := by
    rw [key _ _ 1 (by decide) (by decide), pow_one]
  have hba : B _ (c highTurnback) (c lowTurnback) = t := by
    rw [key _ _ 0 (by decide) (by decide), pow_zero, one_mul]
  have ha : 0 ≤ δ := by simpa [c, haa] using (hpos (.marked 1) (c lowTurnback)).1
  have hq : ∀ s : ℝ, 0 ≤ δ - 2 * s * t + s ^ 2 * (δ * t) := fun s => by
    have h := (hpos (.marked 1) (c lowTurnback - (s : ℂ) • c highTurnback)).1
    simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply,
      map_smul, smul_eq_mul, Complex.conj_ofReal] at h
    erw [haa, hab, hbb, hba] at h
    simp at h
    linarith [h]
  have h0 : 0 < t := ht
  rcases ha.lt_or_eq with hδ | hδ
  · refine ⟨hδ, ?_⟩
    have := hq δ⁻¹
    have e : δ - 2 * δ⁻¹ * t + δ⁻¹ ^ 2 * (δ * t) = δ⁻¹ * (δ ^ 2 - t) := by field_simp; ring
    rw [e] at this
    linarith [(mul_nonneg_iff_of_pos_left (inv_pos.2 hδ)).1 this]
  · subst hδ; have := hq 1; linarith

/-- The list at the loop value three: `μ = 3`, the module `TL` itself, is on it, `μ = √10` and the
number `μ = 0` are not, and `(0, 0, -)` is; of the scalars at positive weight `k` it has the `k`-th
roots of unity. -/
theorem isValid_three :
    (Invariant.loop 9).IsValid (3 : ℝ) ∧ ¬ (Invariant.loop 10).IsValid (3 : ℝ) ∧
      ¬ (Invariant.loop 0).IsValid (3 : ℝ) ∧ (Invariant.shading true).IsValid (3 : ℝ) ∧
      (Invariant.rotation 2 (-1)).IsValid (3 : ℝ) ∧
      ¬ (Invariant.rotation 3 (-1)).IsValid (3 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, fun h => ?_, fun h => lt_irrefl _ h.1, trivial, ?_, fun h => ?_⟩
  · rw [Real.sqrt_le_iff]; norm_num
  · have := (Real.sqrt_le_iff.1 h.2).2
    norm_num at this
  · show (-1 : ℂ) ^ 2 = 1
    norm_num
  · have h' : (-1 : ℂ) ^ 3 = 1 := h
    norm_num at h'

/-- At weight zero the list at `δ` is `μ ^ 2` for the numbers `0 < μ ≤ δ`. -/
theorem isValid_loop_iff {δ t : ℝ} :
    (Invariant.loop t).IsValid δ ↔ ∃ μ : ℝ, 0 < μ ∧ μ ≤ δ ∧ t = μ ^ 2 := by
  refine ⟨fun h => ⟨√t, Real.sqrt_pos.2 h.1, h.2, (Real.sq_sqrt h.1.le).symm⟩, ?_⟩
  rintro ⟨μ, h0, hδ, rfl⟩
  exact ⟨by positivity, (Real.sqrt_sq h0.le).trans_le hδ⟩

/-- With no loop value an invariant is valid if it is on the list at some `δ > 2`, or, what is the
same, at every large `δ`. -/
theorem isValid_iff_exists (inv : Invariant) :
    (inv.IsValid ↔ ∃ δ : ℝ, 2 < δ ∧ inv.IsValid δ) ∧
      (inv.IsValid ↔ ∀ᶠ δ : ℝ in Filter.atTop, inv.IsValid δ) := by
  have key : (inv.IsValid → ∀ᶠ δ : ℝ in Filter.atTop, inv.IsValid δ) ∧
      ∀ δ : ℝ, inv.IsValid δ → inv.IsValid := by
    match inv with
    | .rotation k ω => exact ⟨fun h => .of_forall fun _ => h, fun _ h => h⟩
    | .shading s => exact ⟨fun h => .of_forall fun _ => h, fun _ h => h⟩
    | .loop t =>
      exact ⟨fun h => (Filter.eventually_ge_atTop √t).mono fun δ hδ => ⟨h, hδ⟩, fun _ h => h.1⟩
  refine ⟨⟨fun h => ?_, fun ⟨δ, _, h⟩ => key.2 δ h⟩, key.1, fun h => ?_⟩
  · exact ((Filter.eventually_gt_atTop 2).and (key.1 h)).exists
  · obtain ⟨δ, h⟩ := h.exists
    exact key.2 δ h

/-- Where a positive normalised form exists at `δ`, validity implies the bound `μ ≤ δ`. -/
theorem isValid_iff_of_carriesPositiveForm {δ : ℝ} {inv : Invariant}
    (h : inv.CarriesPositiveForm δ) : inv.IsValid ↔ inv.IsValid δ := by
  match inv, h with
  | .rotation k ω, _ => exact Iff.rfl
  | .shading s, _ => exact Iff.rfl
  | .loop t, h =>
    refine ⟨fun ht => ⟨ht, ?_⟩, fun ht => ht.1⟩
    have h' := le_sq_of_isValid_of_carriesPositiveForm ht h
    exact Real.sqrt_le_iff.2 ⟨h'.1.le, h'.2⟩

/-- For the invariant of an irreducible Hilbert representation at `δ` the bound `μ ≤ δ` holds, so
validity with and without the loop value are the same. -/
theorem isValid_iff_of_hasInvariant {δ : ℝ} {V : ShadedRep.{u} δ}
    (hV : V.IsIrreducible) {inv : Invariant} (h : V.HasInvariant inv) :
    inv.IsValid ↔ inv.IsValid δ :=
  isValid_iff_of_carriesPositiveForm
    (HilbertRep.carriesPositiveForm (fun E D => E.2.comp D.2) (fun D => D.2.adjoint) hV h)

/-- **The classification with the list at `δ`.** An irreducible Hilbert representation at `δ` has
exactly one invariant on the list at `δ`, which determines it up to unitary equivalence, and an
invariant on the list occurs exactly when its lowest weight module carries a positive form. -/
theorem classification_isValid (δ : ℝ) :
    (∀ V : ShadedRep.{u} δ, V.IsIrreducible →
      ∃! inv : Invariant, inv.IsValid δ ∧ V.HasInvariant inv) ∧
    (∀ (V : ShadedRep.{u} δ) (W : ShadedRep.{v} δ), V.IsIrreducible → W.IsIrreducible →
      ∀ inv inv' : Invariant, inv.IsValid δ → V.HasInvariant inv → inv'.IsValid δ →
        W.HasInvariant inv' → (V.UnitarilyEquivalent W ↔ inv = inv')) ∧
    ∀ inv : Invariant, inv.IsValid δ →
      ((∃ V : ShadedRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant inv) ↔
        inv.CarriesPositiveForm δ) := by
  have hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      Diagram.IsShaded x z (E.1.comp D.1) := fun E D => E.2.comp D.2
  have ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint :=
    fun D => D.2.adjoint
  have hv : ∀ {inv : Invariant}, inv.IsValid δ → inv.IsValid := fun {inv} h =>
    match inv, h with
    | .rotation _ _, h => h
    | .loop _, h => h.1
    | .shading _, h => h
  refine ⟨fun V hV => ?_, fun V W hV hW inv inv' hi hVi hi' hWi =>
    HilbertRep.unitarilyEquivalent_iff_invariant @hc @ha hV hW (hv hi) hVi (hv hi') hWi,
    fun inv hi => ⟨fun ⟨V, hV, hVi⟩ => HilbertRep.carriesPositiveForm @hc @ha hV hVi,
      inv.exists_irreducible_of_carriesPositiveForm (hv hi)⟩⟩
  obtain ⟨inv, ⟨hi, hVi⟩, hu⟩ := HilbertRep.existsUnique_invariant @hc @ha hV
  exact ⟨inv, ⟨(isValid_iff_of_hasInvariant hV hVi).1 hi, hVi⟩, fun j hj => hu j ⟨hv hj.1, hj.2⟩⟩

/-- The space of the module of `(0, t)` at its lowest weight is spanned by the radial class, so,
being nonzero, it is a line. -/
theorem span_radial_loop (t : ℝ)
    (v : (Invariant.loop t).LowestWeightModule (Invariant.loop t).base) :
    ∃ c : ℂ, v = c • (Invariant.loop t).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩ := by
  have key : ∀ D : ShadedDiagram (Invariant.loop t).base (Invariant.loop t).base, ∃ c : ℂ,
      (Invariant.loop t).classOf D =
        c • (Invariant.loop t).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩ := by
    intro D
    obtain ⟨j, hj⟩ : ∃ j, D.1.loops = 2 * j := by
      have := D.2.2 (fun a => a.2.elim0) 0 0 (fun a => a.2.elim0) (fun a => a.2.elim0)
      simp [ShadedObj.gapShade, Invariant.base] at this
      exact ⟨D.1.loops / 2, by omega⟩
    induction j generalizing D with
    | zero =>
      refine ⟨1, ?_⟩
      rw [one_smul]
      congr 1
      refine Subtype.ext (Diagram.ext (funext fun x => ?_) (by simpa [Diagram.id] using hj))
      rcases x with x | x <;> exact x.2.elim0
    | succ j ih =>
      let D₀ : ShadedDiagram (Invariant.loop t).base (Invariant.loop t).base :=
        ⟨Diagram.concentric (2 * j), by
          have h := Diagram.isShaded_concentric false (2 * j)
          rw [if_pos (Nat.mul_mod_right 2 j)] at h
          exact h⟩
      obtain ⟨c, hc⟩ := ih D₀ rfl
      refine ⟨(t : ℂ) * c, ?_⟩
      refine (classOf_eq_smul t D₀ D ?_).trans ((congrArg ((t : ℂ) • ·) hc).trans (smul_smul _ _ _))
      refine (Diagram.comp_concentric_eq ?_ ?_).symm
      · funext x
        rcases x with x | x <;> exact x.2.elim0
      · show D.1.loops = 2 + 2 * j
        omega
  induction v using Submodule.Quotient.induction_on with
  | _ w =>
    induction w using Finsupp.induction_linear with
    | zero => exact ⟨0, (zero_smul ℂ _).symm⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, (congrArg₂ (· + ·) hc hd).trans (add_smul c d _).symm⟩
    | single D b =>
      obtain ⟨c, hc⟩ := key D
      refine ⟨b * c, ?_⟩
      have e : Finsupp.single D b = b • Finsupp.single D (1 : ℂ) :=
        (Finsupp.smul_single_one D b).symm
      rw [e]
      exact (congrArg (b • ·) hc).trans (smul_smul b c _)

/-- Maps out of a lowest weight module are determined on the classes of diagrams. -/
theorem ext_classOf {inv : Invariant} {x : ShadedObj} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : inv.LowestWeightModule x →ₗ[ℂ] M}
    (h : ∀ D, f (inv.classOf D) = g (inv.classOf D)) : f = g := by
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with
  | _ m =>
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
    | single D a =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, map_smul]
      exact congrArg (a • ·) (h D)

/-- The radial diagram acts as the identity. -/
theorem act_id (inv : Invariant) (δ : ℂ) (x : ShadedObj) :
    inv.act δ (⟨Diagram.id _, Diagram.isShaded_id x⟩ : ShadedDiagram x x) = LinearMap.id := by
  refine ext_classOf fun D => ?_
  rw [Invariant.act_classOf, LinearMap.id_apply]
  simp only [Diagram.circles_id_left, pow_zero, one_smul]
  congr 1
  exact Subtype.ext (Diagram.id_comp _)

/-- The diagrams act by composition: two actions in turn are the action of the composite times
`δ` to the number of circles erased in composing. -/
theorem act_comp (inv : Invariant) (δ : ℂ) {x y z : ShadedObj} (E : ShadedDiagram y z)
    (T : ShadedDiagram x y) :
    inv.act δ E ∘ₗ inv.act δ T =
      δ ^ E.1.circles T.1 • inv.act δ ⟨E.1.comp T.1, E.2.comp T.2⟩ := by
  refine ext_classOf fun D => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Invariant.act_classOf, map_smul,
    smul_smul, ← pow_add]
  have hc := Diagram.circles_assoc E.1 T.1 D.1
  refine congrArg₂ (· • ·) (congrArg (δ ^ ·) (by omega)) (congrArg inv.classOf ?_)
  exact Subtype.ext (Diagram.comp_assoc _ _ _).symm

/-- At its lowest weight the module of every valid invariant is the line of the radial class. -/
theorem finrank_base (inv : Invariant) (hv : inv.IsValid) :
    (Submodule.span ℂ {inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩}) =
        (⊤ : Submodule ℂ (inv.LowestWeightModule inv.base)) ∧
      inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩ ≠ 0 ∧
      Module.finrank ℂ (inv.LowestWeightModule inv.base) = 1 := by
  have hne : inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩ ≠ 0 := fun h => by
    have e := baseFunctional_classOf inv hv ⟨Diagram.id _, Diagram.isShaded_id _⟩
    rw [h, map_zero, baseValue_id] at e
    exact zero_ne_one e
  have htop : ⊤ ≤ Submodule.span ℂ {inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩} := by
    rintro v -
    induction v using Submodule.Quotient.induction_on with
    | _ m =>
      induction m using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [Submodule.Quotient.mk_add]; exact add_mem ha hb
      | single D a =>
        rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem _ _ (Invariant.classOf_base inv D)
  refine ⟨top_le_iff.1 htop, hne, finrank_eq_one_iff'.2 ⟨_, hne, fun w => ?_⟩⟩
  exact Submodule.mem_span_singleton.1 (htop Submodule.mem_top)

/-- Lowering below the lowest weight gives zero: the module of `(k, ω)` vanishes at every
boundary with fewer than `2k` points. -/
theorem subsingleton_below (k : ℕ+) (ω : ℂ) (x : ShadedObj) (h : x.size < 2 * (k : ℕ)) :
    Subsingleton ((Invariant.rotation k ω).LowestWeightModule x) := by
  have h0 : (LinearMap.id : (Invariant.rotation k ω).LowestWeightModule x →ₗ[ℂ] _) = 0 :=
    ext_classOf fun D => classOf_fewer_through k ω D (lt_of_le_of_lt D.1.throughCount_le h)
  exact ⟨fun a b => (DFunLike.congr_fun h0 a).trans (DFunLike.congr_fun h0 b).symm⟩

/-- The module of `(0, 0, s)` is zero at the other empty boundary: a diagram that reaches it has a
closed curve around the hole. -/
theorem subsingleton_other_shading (s : Bool) :
    Subsingleton ((Invariant.shading s).LowestWeightModule (.empty !s)) := by
  have h0 : (LinearMap.id : (Invariant.shading s).LowestWeightModule (.empty !s) →ₗ[ℂ] _) = 0 := by
    refine ext_classOf fun D => classOf_loop s D fun h => ?_
    have := D.2.2 (fun a => a.2.elim0) 0 0 (fun a => a.2.elim0) (fun a => a.2.elim0)
    simp [ShadedObj.gapShade, Invariant.base, h] at this
  exact ⟨fun a b => (DFunLike.congr_fun h0 a).trans (DFunLike.congr_fun h0 b).symm⟩

/-- One step above its lowest weight the module of `(k, ω)` has dimension `2k + 2`, the binomial
coefficient `C(2k+2, 1)`: six for `(2, -1)`. -/
theorem finrank_succ :
    (∀ (k : ℕ+) (ω : ℂ), ω ^ (k : ℕ) = 1 →
      Module.finrank ℂ ((Invariant.rotation k ω).LowestWeightModule (.marked (k + 1))) =
        2 * (k : ℕ) + 2) ∧
      Module.finrank ℂ ((Invariant.rotation 2 (-1)).LowestWeightModule (.marked (2 + 1))) = 6 := by
  have h : ∀ (k : ℕ+) (ω : ℂ), ω ^ (k : ℕ) = 1 →
      Module.finrank ℂ ((Invariant.rotation k ω).LowestWeightModule (.marked (k + 1))) =
        2 * (k : ℕ) + 2 := fun k ω hω =>
    Invariant.finrank_diagramQuotient_succ hω
      (finrank_base (Invariant.rotation k ω) hω).2.1
  exact ⟨h, (h 2 (-1) (by norm_num)).trans rfl⟩

/-- The module of `(k, ω)` has dimension `C(2m, m - k)` at the circles with `2m ≥ 2k` points. -/
theorem finrank_rotation (k : ℕ+) (ω : ℂ) (hω : (Invariant.rotation k ω).IsValid) (x : ShadedObj)
    (hx : (k : ℕ) ≤ x.weight) :
    Module.finrank ℂ ((Invariant.rotation k ω).LowestWeightModule x) =
      (2 * x.weight).choose (x.weight - k) :=
  Checks.AnnularDimension.finrank_rotation hω (Nat.add_sub_cancel' hx).symm

/-- The module of `(0, t)` has dimension `C(2m, m)` at the circles with `2m` points. -/
theorem finrank_loop (t : ℝ) (x : ShadedObj) :
    Module.finrank ℂ ((Invariant.loop t).LowestWeightModule x) = (2 * x.weight).choose x.weight :=
  Checks.AnnularDimension.finrank_loop t x

/-- The module of `(0, 0, s)` has half the dimension `C(2m, m)` at the circles with `2m > 0`
points. -/
theorem two_mul_finrank_shading (s : Bool) (m : ℕ+) :
    2 * Module.finrank ℂ ((Invariant.shading s).LowestWeightModule (.marked m)) =
      (2 * (m : ℕ)).choose m :=
  Checks.AnnularDimension.two_mul_finrank_shading s (Nat.mul_pos two_pos m.pos)

/-- The rotation acts on the generator of `(k, ω)` as `ω` itself, and for a `k`-th root of
unity the generator is not zero. -/
theorem act_rho_generator (k : ℕ+) (ω δ : ℂ) :
    (Invariant.rotation k ω).act δ (ShadedDiagram.rho k)
        ((Invariant.rotation k ω).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩) =
      ω • (Invariant.rotation k ω).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩ := by
  refine (Invariant.act_classOf _ _ _ _).trans ?_
  refine ((congrArg (· • _) ((congrArg (δ ^ ·) (Diagram.circles_id_right _)).trans
    (pow_zero δ))).trans (one_smul ℂ _)).trans ?_
  exact classOf_rotation k ω _ _ ((Diagram.comp_id _).trans (Diagram.id_comp _).symm)

/-- The turnback over one interval, lowered again, gives `δ` times the generator of `(0, t)`,
and the other one gives `t` times it. -/
theorem act_lowering (t : ℝ) (δ : ℂ) :
    (Invariant.loop t).act δ (⟨lowTurnback.1.adjoint, lowTurnback.2.adjoint⟩ :
          ShadedDiagram (.marked 1) (.empty false)) ((Invariant.loop t).classOf lowTurnback) =
        δ • (Invariant.loop t).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩ ∧
      (Invariant.loop t).act δ (⟨lowTurnback.1.adjoint, lowTurnback.2.adjoint⟩ :
          ShadedDiagram (.marked 1) (.empty false)) ((Invariant.loop t).classOf highTurnback) =
        (t : ℂ) • (Invariant.loop t).classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩ := by
  have hD : ∀ D D' : Diagram 0 0, D.loops = D'.loops → D = D' := fun D D' h => by
    ext1
    · funext u
      rcases u with u | u <;> exact (u.2 : Fin 0).elim0
    · exact h
  have h₁ : lowTurnback.1.adjoint.circles lowTurnback.1 = 1 := by decide
  have h₂ : lowTurnback.1.adjoint.circles highTurnback.1 = 0 := by decide
  constructor
  · refine (Invariant.act_classOf _ _ _ _).trans ?_
    refine congrArg₂ (· • ·) ((congrArg (δ ^ ·) h₁).trans (pow_one δ))
      (congrArg (Invariant.loop t).classOf (Subtype.ext ?_))
    exact hD (lowTurnback.1.adjoint.comp lowTurnback.1) (Diagram.id 0) (by decide)
  · refine (Invariant.act_classOf _ _ _ _).trans ?_
    refine ((congrArg (· • _) ((congrArg (δ ^ ·) h₂).trans (pow_zero δ))).trans
      (one_smul ℂ _)).trans
      ?_
    refine classOf_eq_smul t _ _ ?_
    exact (hD (lowTurnback.1.adjoint.comp highTurnback.1) (Diagram.concentric 2) (by decide)).trans
      (Diagram.id_comp _).symm

/-- Invariance says that the action of the reflected diagram is adjoint to that of the diagram
on all vectors. -/
theorem isAdjointForm_iff_act (inv : Invariant) (δ : ℝ)
    (B : ∀ x, inv.LowestWeightModule x →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ) :
    inv.IsInvariantForm δ B ↔ ∀ (x y : ShadedObj) (T : ShadedDiagram x y)
      (D : ShadedDiagram inv.base x) (w : inv.LowestWeightModule y),
        B y (inv.act δ T (inv.classOf D)) w =
          B x (inv.classOf D) (inv.act δ ⟨T.1.adjoint, T.2.adjoint⟩ w) := by
  constructor
  · intro h x y T D
    refine DFunLike.congr_fun (ext_classOf (f := B y (inv.act δ T (inv.classOf D)))
      (g := B x (inv.classOf D) ∘ₗ inv.act δ ⟨T.1.adjoint, T.2.adjoint⟩) fun D' => ?_)
    simp only [LinearMap.comp_apply, Invariant.act_classOf, map_smul, LinearMap.map_smulₛₗ,
      LinearMap.smul_apply, smul_eq_mul, map_pow, Complex.conj_ofReal]
    exact h x y T D D' _ _ rfl rfl
  · intro h x y T D D' TD T'D' hTD hT'D'
    obtain rfl : TD = ⟨T.1.comp D.1, T.2.comp D.2⟩ := Subtype.ext hTD
    obtain rfl : T'D' = ⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ := Subtype.ext hT'D'
    have h' := h x y T D (inv.classOf D')
    simp only [Invariant.act_classOf, map_smul, LinearMap.map_smulₛₗ,
      LinearMap.smul_apply, smul_eq_mul, map_pow, Complex.conj_ofReal] at h'
    exact h'

/-- Every valid invariant has, at every real loop value, an invariant form with the value one at
the generator. -/
theorem exists_adjointForm (inv : Invariant) (hv : inv.IsValid) (δ : ℝ) :
    ∃ B, inv.IsInvariantForm δ B ∧
      B inv.base (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩)
        (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩) = 1 :=
  ⟨jonesForm inv hv δ, isAdjointForm_jonesForm inv hv δ, jonesForm_radial inv hv δ⟩

/-- An invariant form on the module of a valid invariant is determined by its value at the
generator: exactly one has the value one there, and it is Hermitian. -/
theorem existsUnique_invariantForm (inv : Invariant) (hv : inv.IsValid) (δ : ℝ) :
    ∃! B : ∀ x, inv.LowestWeightModule x →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ,
      inv.IsInvariantForm δ B ∧ B inv.base (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩)
        (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩) = 1 := by
  refine ⟨_, ⟨isAdjointForm_jonesForm inv hv δ, jonesForm_radial inv hv δ⟩, fun B ⟨h, h1⟩ => ?_⟩
  have key : ∀ x D, B x (inv.classOf D) = jonesForm inv hv δ x (inv.classOf D) := by
    intro x D
    refine ext_classOf fun D' => ?_
    let I : ShadedDiagram inv.base inv.base := ⟨Diagram.id _, Diagram.isShaded_id _⟩
    let E : ShadedDiagram inv.base inv.base := ⟨D.1.adjoint.comp D'.1, D.2.adjoint.comp D'.2⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Invariant.classOf_base inv E)
    have hE : ∀ B' : ∀ x, inv.LowestWeightModule x →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ,
        inv.IsInvariantForm δ B' → B' inv.base (inv.classOf I) (inv.classOf I) = 1 →
        B' x (inv.classOf D) (inv.classOf D') = (δ : ℂ) ^ D.1.adjoint.circles D'.1 * c := by
      intro B' h' h1'
      have := h' inv.base x D I D' D E (Diagram.comp_id _).symm rfl
      rw [Diagram.circles_id_right, pow_zero, one_mul, ← hc, map_smul, h1', smul_eq_mul,
        mul_one] at this
      exact this
    exact (hE B h h1).trans
      (hE _ (isAdjointForm_jonesForm inv hv δ) (jonesForm_radial inv hv δ)).symm
  funext x
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with
  | _ m =>
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
    | single D a =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, LinearMap.map_smulₛₗ,
        LinearMap.map_smulₛₗ]
      exact congrArg (starRingEnd ℂ a • ·) (key x D)

/-- An invariant form with a real value at the generator is Hermitian, although only the adjoint
of a diagram is asked for. -/
theorem invariantForm_conj {inv : Invariant} (hv : inv.IsValid) {δ : ℝ}
    {B : ∀ x, inv.LowestWeightModule x →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ}
    (hB : inv.IsInvariantForm δ B)
    (h1 : B inv.base (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩)
      (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩) = 1)
    (x : ShadedObj) (v w : inv.LowestWeightModule x) :
    B x v w = starRingEnd ℂ (B x w v) := by
  obtain rfl := (existsUnique_invariantForm inv hv δ).unique ⟨hB, h1⟩
    ⟨isAdjointForm_jonesForm inv hv δ, jonesForm_radial inv hv δ⟩
  have e : ∀ (D : ShadedDiagram inv.base x) (a : ℂ),
      (Submodule.Quotient.mk (Finsupp.single D a) : inv.LowestWeightModule x) =
        a • inv.classOf D := fun D a => by
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]; rfl
  induction v using Submodule.Quotient.induction_on with
  | _ m =>
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, ha, hb]
    | single D a =>
      induction w using Submodule.Quotient.induction_on with
      | _ n =>
        induction n using Finsupp.induction_linear with
        | zero => simp
        | add b c hb hc =>
          simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, hb, hc]
        | single D' b =>
          have h := pairing_conj inv hv δ D' D
          rw [pairing_classOf, pairing_classOf, ← jonesForm_classOf inv hv,
            ← jonesForm_classOf inv hv] at h
          simp only [e, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul,
            Complex.conj_conj, h]
          ring

/-- At loop value `√2` an invariant normalised form on the module of `(0, 1)` gives the turnback
over one interval the square `√2`. -/
theorem jonesForm_sqrt_two_square :
    ∃ B, (Invariant.loop 1).IsInvariantForm (√2) B ∧
      B (.marked 1) ((Invariant.loop 1).classOf lowTurnback)
        ((Invariant.loop 1).classOf lowTurnback) = ((√2 : ℝ) : ℂ) :=
  ⟨jonesForm (Invariant.loop 1) one_pos (√2), isAdjointForm_jonesForm _ _ _,
    (invariantForm_values _ (isAdjointForm_jonesForm _ _ _) (jonesForm_radial _ _ _)).1⟩

/-- At loop value `√2` Jones's form on the module of `(0, 1)` is invariant; the same pairing with
the two powers of `√2` exchanged, or with both on one side, is not. -/
theorem jonesForm_sqrt_two :
    ∃ B, (Invariant.loop 1).IsInvariantForm (√2) B ∧
      let c := fun {x} (D : ShadedDiagram (.empty false) x) => (Invariant.loop 1).classOf D
      let I := fun f g : ℕ → ℕ → ℂ => ∀ (x y : ShadedObj) (T : ShadedDiagram x y)
        (D : ShadedDiagram (.empty false) x) (D' : ShadedDiagram (.empty false) y),
        f (T.1.circles D.1) (T.1.adjoint.circles D'.1) *
            B y (c ⟨T.1.comp D.1, T.2.comp D.2⟩) (c D') =
          g (T.1.circles D.1) (T.1.adjoint.circles D'.1) *
            B x (c D) (c ⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩)
      ¬ I (fun _ n => (√2 : ℝ) ^ n) (fun m _ => (√2 : ℝ) ^ m) ∧
        ¬ I (fun m n => (√2 : ℝ) ^ (m + n)) fun _ _ => 1 := by
  have hv : (Invariant.loop 1).IsValid := one_pos
  set B := jonesForm (Invariant.loop 1) hv (√2) with hBdef
  let I : ShadedDiagram (Invariant.loop 1).base (.empty false) :=
    ⟨Diagram.id _, Diagram.isShaded_id _⟩
  have hlow := (invariantForm_values B (isAdjointForm_jonesForm _ hv _)
    (jonesForm_radial _ hv _)).1
  have hI : B (.empty false) ((Invariant.loop 1).classOf I) ((Invariant.loop 1).classOf I) = 1 :=
    jonesForm_radial _ hv _
  have hTD : (⟨lowTurnback.1.comp I.1, lowTurnback.2.comp I.2⟩ :
      ShadedDiagram (Invariant.loop 1).base (.marked 1)) = lowTurnback :=
    Subtype.ext (Diagram.comp_id _)
  have hT' : (⟨lowTurnback.1.adjoint.comp lowTurnback.1,
      lowTurnback.2.adjoint.comp lowTurnback.2⟩ :
      ShadedDiagram (Invariant.loop 1).base (.empty false)) = I := by
    refine Subtype.ext (Diagram.ext (funext fun u => ?_) (by decide))
    rcases u with u | u <;> exact (u.2 : Fin 0).elim0
  have h₀ : lowTurnback.1.circles I.1 = 0 := Diagram.circles_id_right _
  have h₁ : lowTurnback.1.adjoint.circles lowTurnback.1 = 1 := by decide
  have hne : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) ≠ 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨B, isAdjointForm_jonesForm _ hv _, fun h => hne ?_, fun h => hne ?_⟩
  all_goals
    have h' := h (.empty false) (.marked 1) lowTurnback I lowTurnback
    erw [h₀, h₁, hTD, hT', hI, hlow] at h'
    simpa using h'

end AnnularTL.LowestWeightSanity
