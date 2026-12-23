/-
Tests for the prefactorization algebra of classical observables.
-/
import Canon.FieldTheory.BV.Models.FreeFieldLine
import Canon.FieldTheory.BV.Observables.Sanity
import Canon.FieldTheory.WeissDescent.Sanity
import Canon.Lemmas.FieldTheory.BV.Product
import Canon.Lemmas.StatementNotions.ClassicalObservables.Antifield
import Canon.Lemmas.StatementNotions.ClassicalObservables.Existence
import Canon.StatementNotions.ClassicalObservablesAlgebra

/-!
# Sanity checks for the algebra of classical observables

Every theory has an algebra of classical observables, unique up to isomorphism, with values in
commutative dg algebras.  For a scalar on the line the evaluations at points lie over the open sets
around them and multiply; on a point the equation of motion is the differential of the antifield,
so that functions are taken on the solutions and theories of two masses have different algebras.
-/

namespace StatementNotions.ClassicalObservablesAlgebraTests

open BVTheory TopologicalSpace ObservablesTests ClassicalObservables
open scoped Manifold ContDiff

noncomputable section

section General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M}

/-- Every theory has an algebra of classical observables. -/
theorem exists_isClassicalObservablesAlgebra (T : ClassicalTheory n M) :
    ∃ (F : PrefactorizationAlgebra.{0} ℝ M) (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle)
      (d : Jet T.bundle → Jet T.bundle), IsClassicalObservablesAlgebra T F e d :=
  let ⟨F, e, hF⟩ := exists_isAlgebraOfElements T
  ⟨F, e, T.observableDifferential, hF,
    fun _ _ O _ => T.isObservableDifferential_observableDifferential O⟩

variable {F F' : PrefactorizationAlgebra.{0} ℝ M} {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}
  {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet T.bundle} {d d' : Jet T.bundle → Jet T.bundle}

/-- The theory determines the differential of each observable. -/
theorem differential_eq (h : IsClassicalObservablesAlgebra T F e d) (U : Opens M) {p : ℤ}
    {O : Jet T.bundle} (hO : IsClassicalObservable (U : Set M) p O) :
    d O = T.observableDifferential O := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  obtain ⟨a, rfl⟩ := (h.range_eq U p).ge hO
  exact ClassicalTests.isObservableDifferential_unique T U.isOpen hO
    ((h.range_eq U (p + 1)).le ⟨_, h.map_d U p a⟩) (h.isObservableDifferential U p _ hO)

/-- Two algebras of classical observables of a theory are isomorphic, compatibly with their
identifications, the differentials, the extensions, the products and the units. -/
theorem exists_iso (h : IsClassicalObservablesAlgebra T F e d)
    (h' : IsClassicalObservablesAlgebra T F' e' d') :
    ∃ φ : ∀ U p, (F.obj U).X p ≃ₗ[ℝ] (F'.obj U).X p,
      (∀ U p a, e' U p (φ U p a) = e U p a) ∧
      (∀ U p a, φ U (p + 1) ((F.obj U).d p (p + 1) a) = (F'.obj U).d p (p + 1) (φ U p a)) ∧
      (∀ {U W : Opens M} (h : U ≤ W) p a,
        φ W p ((F.extend h).f p a) = (F'.extend h).f p (φ U p a)) ∧
      (∀ {U U' W : Opens M} (hU : U ≤ W) (hU' : U' ≤ W) (h : Disjoint U U') {p q r : ℤ}
        (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj U').X q),
        φ W r (F.mul hU hU' h hr a b) = F'.mul hU hU' h hr (φ U p a) (φ U' q b)) ∧
      φ ⊥ 0 F.one = F'.one :=
  WeissDescentTests.isAlgebraOfElements_iso h.toIsAlgebraOfElements
    { h'.toIsAlgebraOfElements with
      map_d := fun U p a => by
        have ha := (h'.range_eq U p).le ⟨a, rfl⟩
        rw [h'.map_d, differential_eq h' U ha, differential_eq h U ha] }

/-- Descent for Weiss covers holds, so the classical observables form a factorization algebra. -/
theorem descent (h : IsClassicalObservablesAlgebra T F e d) :
    SatisfiesWeissDescent (P := fun k => Functional T.bundle k)
      (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O}) d := by
  have := T.isManifold
  have := T.t2Space
  have hT := isCommDGAlgebraOn T
  have hd : ∀ (U : Opens M) (p : ℤ) (O : Jet T.bundle), IsClassicalObservable (U : Set M) p O →
      d O = T.observableDifferential O := fun U p O hO => differential_eq h U hO
  refine T.classicalObservables_satisfiesWeissDescent d (fun U p O hO => ?_)
    h.isObservableDifferential (fun U p O O' hO hO' => ?_) fun U p O hO => ?_
  · rw [hd U p O hO]
    exact (hT U).d_mem p O hO
  · rw [hd U p O hO, hd U p O' hO', hd U p (O + O') ((hT U).add_mem p O hO O' hO')]
    exact (hT U).d_add p O hO O' hO'
  · rw [hd U p O hO, hd U (p + 1) _ ((hT U).d_mem p O hO)]
    exact (hT U).d_d p O hO

/-- Each value is a commutative differential graded algebra. -/
theorem isCommDGAlgebraOn_range (h : IsClassicalObservablesAlgebra T F e d) (U : Opens M) :
    IsCommDGAlgebraOn ℝ (fun p => Set.range (e U p)) (observableOne T.bundle) observableMul
      T.observableDifferential := by
  simp_rw [h.range_eq]
  exact isCommDGAlgebraOn T U

end General

section Line

open FunctionalTests

variable {F : PrefactorizationAlgebra.{0} ℝ (Space 1)}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet (trivialBundle 1 ![0, 1])}
  {d : Jet (trivialBundle 1 ![0, 1]) → Jet (trivialBundle 1 ![0, 1])}

/-- For a scalar on the line the evaluation at a point is an element over the open sets that
contain the point and over no others. -/
theorem evalJet_mem_range_iff (h : IsClassicalObservablesAlgebra Models.lineTheory F e d)
    (x : Space 1) (U : Opens (Space 1)) : evalJet x ∈ Set.range (e U 0) ↔ x ∈ U :=
  (Set.ext_iff.1 (h.range_eq U 0) _).trans (evalJet_mem_observables_iff x U)

/-- An evaluation has a single coefficient, that of degree one. -/
theorem evalJet_eq_zero (p : Space 1) {k : ℕ} (hk : k ≠ 1) : evalJet p k = 0 := by
  funext s
  simp [evalJet, evalAt, hk]

/-- The product of two evaluations, on an array in two places. -/
theorem observableMul_evalJet (x y : Space 1) {s : Kernel (trivialBundle 1 ![0, 1]) 2}
    (hs : IsSmoothKernel s) :
    observableMul (evalJet x) (evalJet y) 2 s =
      s ![x, y] (fun _ => 0) + s ![y, x] fun _ => 0 := by
  rw [observableMul_of_smooth _ _ hs]
  simp only [jetMul, Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
  · show shuffleProduct (evalJet x 1) (evalJet y 1) s = _
    have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have ht : ∀ {t : Kernel (trivialBundle 1 ![0, 1]) 2}, IsSmoothKernel t →
        tensor (evalJet x 1) (evalJet y 1) t = t ![x, y] fun _ => 0 := fun {t} ht => by
      have hd : IsDistribution (evalJet y 1) := isDistribution_evalAt _ _
      have hc : IsCompact (distSupport (evalJet y 1)) := by
        rw [distSupport_evalJet]; exact isCompact_singleton
      rw [tensor_apply]
      refine (evalJet_one x (isSmoothKernel_apply_tensorSlice hd hc ht)).trans
        ((evalJet_one y (ht.tensorSlice _ _)).trans ?_)
      rw [tensorSlice, show Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) = ![x, y] by
        funext i; fin_cases i <;> rfl, show Fin.append (fun _ : Fin 1 => (0 : Fin 2))
          (fun _ : Fin 1 => (0 : Fin 2)) = fun _ => 0 by funext i; fin_cases i <;> rfl]
      simp [FieldBundle.wordDegree]
    simp only [shuffleProduct, shuffles_one_one, he]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, ht (hs.reindex _), ht (hs.reindex _)]
    simp [reindex, koszulSign, Function.comp_def]
    exact congrArg (fun z => s z fun _ => 0) (by funext i; fin_cases i <;> rfl)
  · intro p _ hp
    rcases Classical.em (p.1.1 = 1) with h1 | h1
    · have h2 : p.1.2 ≠ 1 := fun h2 => hp (Subtype.ext (Prod.ext h1 h2))
      show shuffleProduct (evalJet x p.1.1) (evalJet y p.1.2) _ = 0
      rw [evalJet_eq_zero y h2]
      exact Finset.sum_eq_zero fun _ _ => by
        show evalJet x p.1.1 (0 : Kernel (trivialBundle 1 ![0, 1]) p.1.1) = 0
        simp [evalJet, evalAt]
    · show shuffleProduct (evalJet x p.1.1) (evalJet y p.1.2) _ = 0
      rw [evalJet_eq_zero x h1]
      exact Finset.sum_eq_zero fun _ _ => rfl
  · simp

/-- Evaluations at points `x` and `y` of disjoint open sets multiply to the function
`φ ↦ φ(x) φ(y)`, whose second Taylor coefficient is `φ ⊗ ψ ↦ φ(x) ψ(y) + φ(y) ψ(x)`. -/
theorem mul_evalJet (h : IsClassicalObservablesAlgebra Models.lineTheory F e d)
    {U V W : Opens (Space 1)} (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) {a : (F.obj U).X 0}
    {b : (F.obj V).X 0} {x y : Space 1} (ha : e U 0 a = evalJet x) (hb : e V 0 b = evalJet y)
    {s : Kernel (trivialBundle 1 ![0, 1]) 2} (hs : IsSmoothKernel s) :
    e W 0 (F.mul hU hV hd (zero_add 0) a b) 2 s = s ![x, y] (fun _ => 0) + s ![y, x] fun _ => 0 :=
  (congrFun (congrFun ((h.map_mul hU hV hd (zero_add 0) a b).trans
    (congrArg₂ observableMul ha hb)) 2) s).trans (observableMul_evalJet x y hs)

/-- The observables with smooth first derivative form another algebra: no evaluation at a point
is among them. -/
theorem not_isClassicalObservablesAlgebra_smoothObservables
    (h : F.IsAlgebraOfElements e lineTheory.smoothObservables
      (observableOne (trivialBundle 1 ![0, 1])) observableMul d) :
    ¬IsClassicalObservablesAlgebra Models.lineTheory F e d := fun h' => by
  have h0 := (evalJet_mem_range_iff h' 0 ⊤).2 trivial
  rw [h.range_eq] at h0
  exact evalJet_notMem_smoothObservables ⊤ h0

end Line

section Point

open PointModel

variable {F : PrefactorizationAlgebra.{0} ℝ Pt}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet (bundle ![0, 1])}
  {d : Jet (bundle ![0, 1]) → Jet (bundle ![0, 1])} {q q' : ℝ}

/-- The antifield of a scalar `φ` with the action `q φ² / 2` on a point is an element of degree
`-1`, and its differential is the equation of motion `q φ`. -/
theorem exists_antifield (h : IsClassicalObservablesAlgebra (scalar q) F e d) :
    ∃ a : (F.obj ⊤).X (-1), e ⊤ (-1) a = coord 1 ∧ ∀ w : Kernel (bundle ![0, 1]) 1,
      e ⊤ (-1 + 1) ((F.obj ⊤).d (-1) (-1 + 1) a) 1 w = q * w (origin 1) fun _ => 0 := by
  have ho := Opens.coe_top (α := Pt) ▸ isClassicalObservable_antifield
  obtain ⟨a, ha⟩ := (h.range_eq ⊤ (-1)).ge ho
  have hd := (h.map_d ⊤ (-1) a).trans ((congrArg d ha).trans (differential_eq h ⊤ ho))
  exact ⟨a, ha, fun w =>
    (congrFun (congrFun hd 1) w).trans (observableDifferential_antifield q w)⟩

/-- Over the empty open set there is no antifield. -/
theorem antifield_notMem_range (h : IsClassicalObservablesAlgebra (scalar q) F e d) :
    coord 1 ∉ Set.range (e ⊥ (-1)) := fun ha =>
  not_isClassicalObservable_antifield (Opens.coe_bot (α := Pt) ▸ (h.range_eq ⊥ (-1)).le ha)

/-- So an algebra of observables for one mass is none for another. -/
theorem mass_eq (h : IsClassicalObservablesAlgebra (scalar q) F e d)
    (h' : IsClassicalObservablesAlgebra (scalar q') F e d) : q = q' := by
  obtain ⟨a, ha, hd⟩ := exists_antifield h
  obtain ⟨b, hb, hd'⟩ := exists_antifield h'
  obtain rfl := h.injective ⊤ (-1) (ha.trans hb.symm)
  simpa using (hd fun _ _ => 1).symm.trans (hd' fun _ _ => 1)

end Point

end

end StatementNotions.ClassicalObservablesAlgebraTests
